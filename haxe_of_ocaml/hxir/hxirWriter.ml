(*
	Writer for HXIR (Haxe IR): `--hxir-out <file>`.

	Turns the typed modules of the user's class paths into one HXIR-Core module,
	so that Haxe is one more frontend of HXIR (the format of chir-lab's CHIR-Core,
	docs/chir-schema.json). It runs right after typing, before the filters: the pattern
	matcher has already produced switch / enumIndex / enumParameter, but
	closures, exceptions and inlining have not been rewritten yet.

	Only the part of Haxe that HXIR can express is accepted. The rest is
	reported at its position:
	- a class becomes a record (core tier) when nothing of it is lost: not in a
	  hierarchy, plain fields without initial values, no methods, and a
	  constructor, if any, that takes the fields in order
	- every other class or interface uses the obj tier (the module lists
	  "obj" in `uses`): `class` / `interface` declarations with a method table,
	  `global` for static vars, and the nodes new, virtCall, directCall
	  (super.m()), ctorCall (super()), global
	- Dynamic, null, anonymous structures and casts use the dyn tier; types and
	  functions that are not part of the module (the standard library, other
	  libraries) use the host tier: `extern` declarations and externCall /
	  externField / typeRef / foreign
	- what only Haxe needs to give the program back as it was (paths, statics'
	  classes, metadata, properties, variable access, __init__, generic
	  instances) is kept in haxe:* attributes; other backends ignore them

	-D hxir-partial writes only the modules whose declarations all convert;
	the others stay in source, are referenced as externs, and are listed in
	<file>.excluded.txt with the reason.

	Haxe leaves some things to the target (Float printing, String units, Int
	overflow). Compiled through HXIR they follow HXIR's rules instead.
*)
open Globals
open Ast
open Type
open Json

let error msg p = Error.raise_typing_error ("[hxir-out] " ^ msg) p

(* HXIR types *)
type cty =
	| CInt | CFloat | CBool | CString | CVoid | CDyn | CChar
	| CArray of cty
	| CFn of cty list * cty * int list      (* parameters, result, indices of the optional ones *)
	| CInst of int * cty list
	| CParam of int
	(* dyn tier *)
	| CAny
	| CNull of cty                          (* Null<T>: T or null *)
	| CAnon of (string * cty * bool * (string * Json.t) list) list (* structural type: name, type, optional, Haxe attributes *)
	(* host tier *)
	| CStatics of int                       (* a type used as a value (its statics) *)

let rec ty_json = function
	| CInt -> JString "int" | CFloat -> JString "float" | CBool -> JString "bool"
	| CString -> JString "string" | CVoid -> JString "void" | CDyn -> JString "dyn" | CChar -> JString "char"
	| CArray t -> JObject ["array",ty_json t]
	| CFn (ps,r,opt) -> JObject ["fn",JObject (["params",JArray (List.map ty_json ps); "ret",ty_json r] @
		(if opt = [] then [] else ["opt",JArray (List.map (fun i -> JInt i) opt)]))]
	| CInst (d,args) -> JObject ["inst",JObject ["decl",JInt d; "args",JArray (List.map ty_json args)]]
	| CParam i -> JObject ["param",JInt i]
	| CStatics d -> JObject ["statics",JInt d]
	| CAny -> JString "any"
	| CNull t -> JObject ["null",ty_json t]
	| CAnon fl -> JObject ["anon",JArray (List.map (fun (n,t,opt,attrs) ->
		JObject (["name",JString n; "t",ty_json t] @ (if opt then ["opt",JBool true] else []) @
			(if attrs = [] then [] else ["attrs",JObject attrs]))) fl)]

(* the type without its Null<>: arithmetic and conversions look through it *)
let base = function CNull t -> t | t -> t

(* A HXIR node: its slots are already JSON *)
type cexpr = {
	k : string;
	t : cty;
	p : pos;
	slots : (string * Json.t) list;
}

type cvar = { id : int; name : string; vt : cty; mut : bool }

type decl_ref =
	| RFunc of int                      (* static function or method *)
	| RRecord of int * tclass_field list (* record and its fields, in order *)
	| REnum of int
	| RCtor of int                      (* constructor function of a class *)
	(* obj tier *)
	| RClass of int * tclass_field list * tclass_field list (* own physical instance vars, own methods *)
	| RIface of int * tclass_field list (* methods *)
	| RGlobal of int                    (* static variable *)
	| RNamespace of int                 (* a class with only static members: holds them, and can be a value *)

type ctx = {
	com : Common.context;
	mutable next_id : int;                       (* declaration ids *)
	mutable next_var : int;
	decls : (string,decl_ref) Hashtbl.t;         (* "pack.Class", "pack.Class.field" *)
	vars : (int,cvar) Hashtbl.t;                 (* Haxe v_id -> HXIR variable *)
	static_locals : (int,int) Hashtbl.t;         (* Haxe v_id of a local static -> its global *)
	files : (string,int) Hashtbl.t;
	mutable file_list : string list;
	mutable out : Json.t list;
	(* per declaration *)
	mutable tparams : tclass list;               (* ttp_class of the type parameters in scope *)
	mutable this_var : cvar option;
	mutable ret : cty;                           (* return type of the function being written *)
	mutable anons : tanon list;                  (* structural types being converted, against recursion *)
	mutable typedefs : tdef list;                (* typedefs being expanded: a generic one gives a new anon each time *)
	mutable abstracts : tabstract list;          (* abstracts being expanded to their underlying type *)
	mutable uses_dyn : bool;
	(* host tier *)
	inside : (path,unit) Hashtbl.t;              (* the types that make up the HXIR module *)
	exts : (string,int) Hashtbl.t;               (* extern declarations: types the host (Haxe) provides *)
	mutable uses_host : bool;
}

let key_of path = s_type_path path
let is_var cf = match cf.cf_kind with Var _ -> true | _ -> false

(* how Haxe code may read and write a variable, when that is not plainly *)
let access_attrs cf = match cf.cf_kind with
	| Var { v_read = r; v_write = w } ->
		let name = function
			| AccNormal -> "default" | AccNo -> "null" | AccNever -> "never" | AccCtor -> "ctor"
			| AccCall -> "call" | AccPrivateCall -> "privateCall" | AccInline -> "inline"
			| AccRequire _ -> error "a variable needing @:require is not supported by HXIR" cf.cf_pos
		in
		(if r = AccNormal then [] else ["haxe:read",JString (name r)]) @
		(if w = AccNormal then [] else ["haxe:write",JString (name w)])
	| Method _ -> []
let field_key c cf = key_of c.cl_path ^ "." ^ cf.cf_name

let pos_json ctx p =
	let f = match Hashtbl.find_opt ctx.files p.pfile with
		| Some i -> i
		| None ->
			let i = Hashtbl.length ctx.files in
			Hashtbl.add ctx.files p.pfile i;
			ctx.file_list <- ctx.file_list @ [p.pfile];
			i
	in
	JArray [JInt f; JInt p.pmin; JInt p.pmax]

let to_json ctx e =
	JObject (("k",JString e.k) :: ("t",ty_json e.t) :: ("p",pos_json ctx e.p) :: e.slots)

let mk k t p slots = { k; t; p; slots }

let var_json v =
	JObject (["id",JInt v.id; "name",JString v.name; "t",ty_json v.vt] @ (if v.mut then ["mut",JBool true] else []))

(* Types *)

let is_path c path = c.cl_path = path

(* host tier: a type outside the module is referred to by its Haxe path. The extern
   declaration is written the first time it is needed. *)
let ext_decl ctx mt =
	(* a type that typing made (an instance of a @:generic class, a type a macro defined) has
	   no source file: Haxe could not find it by path in a module read from source *)
	(match mt with
	| TClassDecl { cl_kind = KTypeParameter ttp } ->
		(* a @:const type parameter used as a value, in the body of a @:generic class *)
		error ("type parameter " ^ ttp.ttp_name ^ " cannot be used as a value in HXIR") null_pos
	| _ -> ());
	let m = (t_infos mt).mt_module in
	let tpack = fst (t_infos mt).mt_path and mpack = fst m.m_path in
	let from_source =
		Filename.basename (Path.UniqueKey.lazy_path m.m_extra.m_file) = snd m.m_path ^ ".hx"
		&& (tpack = mpack || tpack = mpack @ ["_" ^ snd m.m_path])
		&& (match mt with TClassDecl { cl_kind = KGenericInstance _ } -> false | _ -> true)
	in
	if not from_source then
		error ("type " ^ key_of (t_infos mt).mt_path ^ " was made while typing and is not part of the HXIR module") null_pos;
	let ti = t_infos mt in
	let key = key_of ti.mt_path in
	match Hashtbl.find_opt ctx.exts key with
	| Some d -> d
	| None ->
		let d = ctx.next_id in
		ctx.next_id <- d + 1;
		Hashtbl.add ctx.exts key d;
		ctx.uses_host <- true;
		let what = match mt with
			| TClassDecl c -> if has_class_flag c CInterface then "interface" else "class"
			| TEnumDecl _ -> "enum"
			| TAbstractDecl _ -> "abstract"
			| TTypeDecl _ -> "typedef"
		in
		ctx.out <- ctx.out @ [JObject ["id",JInt d; "name",JString (snd ti.mt_path); "pos",pos_json ctx ti.mt_pos;
			"tparams",JArray (List.map (fun ttp -> JString ttp.ttp_name) ti.mt_params);
			"kind",JString "extern"; "host",JString "haxe"; "what",JString what;
			"module",JString (key_of ti.mt_module.m_path); "path",JString key]];
		d

(* a class the module does not define: an extern, or a type of the standard library *)
let outside ctx c = has_class_flag c CExtern || not (Hashtbl.mem ctx.inside c.cl_path)

(* Follows typedefs itself (not with `follow`), because HXIR tells T and Null<T> apart *)
let rec convert_type ctx p t = match t with
	| TMono { tm_type = Some t } -> convert_type ctx p t
	| TLazy f -> convert_type ctx p (lazy_type f)
	| TType (td,tl) ->
		if List.memq td ctx.typedefs then error "recursive structural types are not supported by HXIR" p;
		ctx.typedefs <- td :: ctx.typedefs;
		let r = (try convert_type ctx p (apply_typedef td tl) with e -> ctx.typedefs <- List.tl ctx.typedefs; raise e) in
		ctx.typedefs <- List.tl ctx.typedefs;
		r
	| TAbstract ({a_path = ([],"Null")},[t]) ->
		ctx.uses_dyn <- true;
		(match convert_type ctx p t with
		| CNull _ | CDyn | CAny as t -> t
		| t -> CNull t)
	| TAbstract ({a_path = ([],"Any")},[]) -> ctx.uses_dyn <- true; CAny
	| TDynamic None -> ctx.uses_dyn <- true; CDyn
	| TDynamic (Some _) -> ctx.uses_dyn <- true; CDyn (* Dynamic<T>: HXIR keeps only the Dynamic *)
	| TAnon a ->
		(match !(a.a_status) with
		| ClassStatics c -> CStatics (type_decl ctx (TClassDecl c) p)
		| EnumStatics en -> CStatics (type_decl ctx (TEnumDecl en) p)
		| AbstractStatics a -> CStatics (type_decl ctx (TAbstractDecl a) p)
		| _ ->
			if List.memq a ctx.anons then error "recursive structural types are not supported by HXIR" p;
			ctx.uses_dyn <- true;
			ctx.anons <- a :: ctx.anons;
			let fields = (try
				PMap.fold (fun cf acc ->
					(* a method, or a variable with access other than plain: Haxe unification looks at it *)
					let attrs = if is_var cf then access_attrs cf else ["haxe:method",JBool true] in
					(cf.cf_name,convert_type ctx p cf.cf_type,Meta.has Meta.Optional cf.cf_meta,attrs) :: acc) a.a_fields []
				with e -> ctx.anons <- List.tl ctx.anons; raise e) in
			ctx.anons <- List.tl ctx.anons;
			CAnon (List.sort compare fields))
	| t -> convert_follow ctx p (follow t)

and convert_follow ctx p t = match t with
	| TAbstract ({a_path = ([],"Int")},[]) -> CInt
	| TAbstract ({a_path = ([],"Float")},[]) -> CFloat
	| TAbstract ({a_path = ([],"Bool")},[]) -> CBool
	| TAbstract ({a_path = ([],"Void")},[]) -> CVoid
	| TInst ({cl_path = ([],"String")},[]) -> CString
	| TInst ({cl_path = ([],"Array")},[t]) -> CArray (convert_type ctx p t)
	| TInst ({cl_kind = KTypeParameter ttp},[]) ->
		let rec find i = function
			| [] -> error ("type parameter " ^ ttp.ttp_name ^ " is not in scope") p
			| c :: l -> if c == ttp.ttp_class then CParam i else find (i + 1) l
		in
		find 0 ctx.tparams
	| TFun (args,r) ->
		let opt = List.concat (List.mapi (fun i (_,o,_) -> if o then [i] else []) args) in
		CFn (List.map (fun (_,_,t) -> convert_type ctx p t) args,convert_type ctx p r,opt)
	| TEnum (en,params) -> CInst (type_decl ctx (TEnumDecl en) p,List.map (convert_type ctx p) params)
	| TInst (c,params) -> CInst (type_decl ctx (TClassDecl c) p,List.map (convert_type ctx p) params)
	| TAbstract (a,params) when Hashtbl.mem ctx.inside a.a_path && not (Meta.has Meta.CoreType a.a_meta) ->
		(* an abstract of the module is its underlying type *)
		if List.memq a ctx.abstracts then error "recursive abstract types are not supported by HXIR" p;
		ctx.abstracts <- a :: ctx.abstracts;
		let r = (try convert_type ctx p (Abstract.get_underlying_type a params) with e -> ctx.abstracts <- List.tl ctx.abstracts; raise e) in
		ctx.abstracts <- List.tl ctx.abstracts;
		r
	| TAbstract (a,params) -> CInst (ext_decl ctx (TAbstractDecl a),List.map (convert_type ctx p) params)
	| TMono _ -> CDyn (* unconstrained: any type will do *)
	| TDynamic _ | TAnon _ -> convert_type ctx p t
	| t -> error ("type " ^ s_type (print_context()) t ^ " is not supported by HXIR") p

(* the declaration of a class or enum: the module's own, or an extern one *)
and type_decl ctx mt p =
	let key = key_of (t_infos mt).mt_path in
	match Hashtbl.find_opt ctx.decls key,mt with
	| Some (RRecord (d,_) | RClass (d,_,_) | RIface (d,_) | REnum d | RNamespace d),_ -> d
	| _,TClassDecl c when outside ctx c -> ext_decl ctx mt
	| _,TAbstractDecl _ -> ext_decl ctx mt
	| _,TEnumDecl en when not (Hashtbl.mem ctx.inside en.e_path) -> ext_decl ctx mt
	| _ -> error ("type " ^ key ^ " has only static members; it cannot be used as a value in HXIR") p

(* Variables *)

let new_var ctx name vt mut =
	let v = { id = ctx.next_var; name; vt; mut } in
	ctx.next_var <- ctx.next_var + 1;
	v

(* Haxe's own temporaries are named like "`": HXIR names are only hints (variables are ids),
   so give them a plain one *)
let var_name n =
	let ok = function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false in
	if n = "" || not (String.for_all ok n) then "tmp"
	(* inlined abstract methods leave locals named this *)
	else if List.mem n HxirLoader.reserved then n ^ "_"
	else n

let declare ctx (v : tvar) =
	let cv = new_var ctx (var_name v.v_name) (convert_type ctx v.v_pos v.v_type) (not (has_var_flag v VFinal)) in
	Hashtbl.replace ctx.vars v.v_id cv;
	cv

let lookup ctx (v : tvar) p = match Hashtbl.find_opt ctx.vars v.v_id with
	| Some cv -> cv
	| None -> error ("variable " ^ v.v_name ^ " is not in scope") p

let local v p = mk "local" v.vt p ["v",var_json v]

(* Expressions *)

let intrinsic ctx name args t p = mk "intrinsic" t p ["name",JString name; "args",JArray (List.map (to_json ctx) args)]

let const_json = function
	| `Int s -> JObject ["int",JString s]
	| `Float s -> JObject ["float",JString s]
	| `Bool b -> JObject ["bool",JBool b]
	| `String s -> JObject ["string",JString s]

let const c t p = mk "const" t p ["c",const_json c]

let float_string s p =
	let f = try float_of_string s with _ -> error ("bad float literal " ^ s) p in
	if Float.is_nan f then "NaN"
	else if f = Float.infinity then "Infinity"
	else if f = Float.neg_infinity then "-Infinity"
	else Printf.sprintf "%.17g" f

(* Implicit numeric widening: Haxe lets an Int stand where a Float is expected *)
let coerce ctx t e = match base t,e.t with
	| CFloat,CInt -> intrinsic ctx "intToFloat" [e] CFloat e.p
	| _ -> e

let is_dyn = function CDyn | CAny | CNull _ | CAnon _ -> true | _ -> false

let to_string ctx e = match e.t with
	| CString -> e
	| CInt -> intrinsic ctx "intToString" [e] CString e.p
	| CFloat -> intrinsic ctx "floatToString" [e] CString e.p
	| CBool -> intrinsic ctx "boolToString" [e] CString e.p
	(* dyn tier: anything else (null included) is printed the way the host prints it *)
	| _ -> ctx.uses_dyn <- true; intrinsic ctx "dynToString" [e] CString e.p

let unreachable ctx t p = mk "throw" t p ["e",to_json ctx (const (`String "unreachable") CString p)]

(* Type arguments of a generic declaration, read off the instantiated type at the use site *)
let infer_targs ctx p (tps : tclass list) (decl_t : Type.t) (use_t : Type.t) (known : (tclass * Type.t) list) =
	let found = ref known in
	let rec walk a b = match a,follow b with
		| TInst ({cl_kind = KTypeParameter ttp},[]),b when List.memq ttp.ttp_class tps ->
			if not (List.exists (fun (c,_) -> c == ttp.ttp_class) !found) then found := (ttp.ttp_class,b) :: !found
		| TFun (a1,r1),TFun (a2,r2) when List.length a1 = List.length a2 ->
			List.iter2 (fun (_,_,x) (_,_,y) -> walk x y) a1 a2; walk r1 r2
		| (TInst (_,l1) | TEnum (_,l1)),(TInst (_,l2) | TEnum (_,l2)) when List.length l1 = List.length l2 ->
			List.iter2 walk l1 l2
		| TAbstract (_,l1),TAbstract (_,l2) when List.length l1 = List.length l2 ->
			List.iter2 walk l1 l2
		| _ -> ()
	in
	walk (match decl_t with TLazy _ -> follow decl_t | t -> t) use_t;
	List.map (fun c -> match List.find_opt (fun (c',_) -> c' == c) !found with
		| Some (_,t) -> convert_type ctx p t
		| None -> CDyn
	) tps

let class_tparams c = List.map (fun ttp -> ttp.ttp_class) c.cl_params
let is_static c cf = List.memq cf c.cl_ordered_statics
(* the functions of an abstract's implementation class are static, but its parameters are in
   scope (a member function takes `this` of the abstract type) *)
let field_tparams c cf =
	let own = match c.cl_kind with
		| KAbstractImpl a -> List.map (fun ttp -> ttp.ttp_class) a.a_params
		| _ -> if is_static c cf then [] else class_tparams c in
	own @ List.map (fun ttp -> ttp.ttp_class) cf.cf_params

let decl_id ctx key p = match Hashtbl.find_opt ctx.decls key with
	| Some (RFunc d) | Some (RCtor d) -> d
	| _ -> error (key ^ " is not part of the HXIR module") p

let tjson ctx l = JArray (List.map (to_json ctx) l)

(* obj tier: the class or interface that declares an instance member, searched from c upwards.
   Gives the declaration id and the member's index in that declaration's list. *)
let rec find_member ctx pick cf c =
	let here = match Hashtbl.find_opt ctx.decls (key_of c.cl_path) with
		| Some r -> (match pick r with
			| Some (d,l) ->
				let rec index i = function [] -> None | f :: l -> if f == cf then Some (d,i) else index (i + 1) l in
				index 0 l
			| None -> None)
		| None -> None
	in
	match here with
	| Some _ -> here
	| None ->
		let supers = (match c.cl_super with Some (s,_) -> [s] | None -> []) @ List.map fst c.cl_implements in
		List.fold_left (fun acc s -> match acc with Some _ -> acc | None -> find_member ctx pick cf s) None supers

(* the arguments of the class that declares cf, seen from c<pl>; searched like find_member *)
let rec member_args cf c pl =
	if List.memq cf c.cl_ordered_fields then Some pl else
	let supers = (match c.cl_super with Some x -> [x] | None -> []) @ c.cl_implements in
	List.fold_left (fun acc (s,spl) -> match acc with
		| Some _ -> acc
		| None -> member_args cf s (List.map (apply_params c.cl_params pl) spl)) None supers

let member_vars = function RClass (d,vars,_) | RRecord (d,vars) -> Some (d,vars) | _ -> None
let member_methods = function RClass (d,_,ms) | RIface (d,ms) -> Some (d,ms) | _ -> None

let is_obj_class ctx c = match Hashtbl.find_opt ctx.decls (key_of c.cl_path) with
	| Some (RClass _ | RIface _) -> true
	| _ -> false

let obj_decl ctx c p = match Hashtbl.find_opt ctx.decls (key_of c.cl_path) with
	| Some (RClass (d,_,_) | RIface (d,_)) -> d
	| _ when outside ctx c -> ext_decl ctx (TClassDecl c)
	| _ -> error ("class " ^ key_of c.cl_path ^ " is not part of the HXIR module") p

(* the nearest class, from c upwards, that the module does not define *)
let rec extern_owner ctx c = if outside ctx c then Some c else match c.cl_super with
	| Some (s,_) -> extern_owner ctx s
	| None -> None

(* host tier: a member of a class outside the module, by name *)
let extern_member ?fty ctx k c name static recv targs args t p =
	(match (try Some (PMap.find name (if static then c.cl_statics else c.cl_fields)) with Not_found -> None) with
	| Some cf when Meta.has Meta.GenericInstance cf.cf_meta ->
		(* typing made this instance of a @:generic method where it was called: reading the class
		   from source would not have it *)
		error ("instance " ^ name ^ " of a @:generic method of " ^ key_of c.cl_path ^ " is not part of the HXIR module") p
	| _ -> ());
	mk k t p (["decl",JInt (ext_decl ctx (TClassDecl c)); "name",JString name; "static",JBool static;
		"recv",(match recv with Some r -> to_json ctx r | None -> JNull)] @
		(if k = "externCall" then ["targs",JArray (List.map ty_json targs); "args",tjson ctx args] else []) @
		(* the function type typing settled on (an overload, say): the reader need not work it out *)
		(match fty with Some ft -> ["ft",ty_json ft] | None -> []))

(* the constructor that `new c` or `super()` runs: c's own or the nearest inherited one *)
let rec ctor_of c = match c.cl_constructor,c.cl_super with
	| Some cf,_ -> Some cf
	| None,Some (s,_) -> ctor_of s
	| None,None -> None

let binop_name = function
	| OpAdd -> "add" | OpSub -> "sub" | OpMult -> "mul" | OpDiv -> "div" | OpMod -> "mod"
	| OpEq -> "eq" | OpNotEq -> "ne" | OpLt -> "lt" | OpLte -> "le" | OpGt -> "gt" | OpGte -> "ge"
	| OpBoolAnd -> "and" | OpBoolOr -> "or"
	| OpAnd -> "band" | OpOr -> "bor" | OpXor -> "bxor" | OpShl -> "shl" | OpShr -> "shr" | OpUShr -> "ushr"
	| _ -> raise Not_found

let rec expr ctx (e : texpr) : cexpr =
	let p = e.epos in
	let ty () = convert_type ctx p e.etype in
	(* break/continue give their surroundings the type Dynamic: such a block or if has no value *)
	(* a Dynamic block or if is a statement, unless it ends in values (an inlined call, an argument of Dynamic type) *)
	let rec gives_value e = match e.eexpr with
		| TBlock el -> (match List.rev el with last :: _ -> gives_value last | [] -> false)
		| TIf (_,a,Some b) -> gives_value a && gives_value b
		| TReturn _ | TThrow _ | TBreak | TContinue | TIf (_,_,None) | TWhile _ | TVar _ -> false
		| _ -> not (ExtType.is_void (follow e.etype))
	in
	let ty_ctl () = match follow e.etype with TDynamic _ when not (gives_value e) -> CVoid | _ -> ty () in
	match e.eexpr with
	| TConst c ->
		(match c with
		| TInt i -> const (`Int (Int32.to_string i)) CInt p
		| TFloat s -> const (`Float (float_string s p)) CFloat p
		| TString s -> const (`String s) CString p
		| TBool b -> const (`Bool b) CBool p
		| TThis -> (match ctx.this_var with Some v -> local v p | None -> error "this outside a method" p)
		| TNull -> ctx.uses_dyn <- true; mk "null" (ty ()) p []
		| TSuper -> error "super is not supported by HXIR" p)
	| TLocal v when Hashtbl.mem ctx.static_locals v.v_id -> mk "global" (ty ()) p ["decl",JInt (Hashtbl.find ctx.static_locals v.v_id)]
	| TLocal v -> local (lookup ctx v p) p
	| TParenthesis e | TMeta (_,e) -> expr ctx e
	| TCast (e1,None) ->
		let x = expr ctx e1 in
		let t = ty () in
		if x.t = t then x
		(* Haxe's implicit casts (subclass to class, abstract to its implementation, to and
		   from Dynamic, ...) change only the type: HXIR's cast is the same *)
		else mk "cast" t p ["e",to_json ctx x]
	| TCast _ -> error "casts are not supported by HXIR" p
	| TArray (a,i) -> mk "index" (ty ()) p ["a",to_json ctx (expr ctx a); "i",to_json ctx (expr ctx i)]
	| TArrayDecl el ->
		let t = ty () in
		let el = List.map (fun x -> coerce ctx (match t with CArray t -> t | _ -> t) (expr ctx x)) el in
		mk "arrayDecl" t p ["es",tjson ctx el]
	| TBinop ((OpAssign | OpAssignOp _) as op,a,b) ->
		(* as a value, an assignment gives the new value of its left side *)
		let set = binop ctx op a b CVoid p in
		let l = expr ctx a in
		mk "block" l.t p ["es",tjson ctx [set; l]]
	| TBinop (op,a,b) -> binop ctx op a b (ty ()) p
	| TUnop ((Increment | Decrement) as op,flag,x) -> incdec ctx op flag x p false
	| TUnop (Neg,_,x) -> let x = expr ctx x in mk "unop" x.t p ["op",JString "neg"; "a",to_json ctx x]
	| TUnop (Not,_,x) -> mk "unop" CBool p ["op",JString "not"; "a",to_json ctx (expr ctx x)]
	| TUnop (NegBits,_,x) -> mk "unop" CInt p ["op",JString "bnot"; "a",to_json ctx (expr ctx x)]
	| TUnop _ -> error "this unary operator is not supported by HXIR" p
	| TField (x,fa) -> field ctx e x fa p
	| TCall (f,args) -> call ctx e f args p
	| TNew (c,params,args) when is_obj_class ctx c || outside ctx c ->
		let ctor_t = match ctor_of c with Some cf -> apply_params c.cl_params params cf.cf_type | None -> t_dynamic in
		mk "new" (ty ()) p ["decl",JInt (type_decl ctx (TClassDecl c) p); "targs",JArray (List.map (fun t -> ty_json (convert_type ctx p t)) params);
			"args",tjson ctx (coerce_params ctx ctor_t (List.map (expr ctx) args))]
	| TNew (c,params,args) ->
		(* a record's constructor takes its fields in order *)
		(match Hashtbl.find_opt ctx.decls (key_of c.cl_path) with
		| Some (RRecord (d,fields)) ->
			let targs = List.map (convert_type ctx p) params in
			let values = List.map2 (fun f a -> coerce ctx (convert_type ctx p (apply_params c.cl_params params f.cf_type)) (expr ctx a)) fields args in
			mk "newRecord" (ty ()) p ["decl",JInt d; "targs",JArray (List.map ty_json targs); "args",tjson ctx values]
		| _ -> error (key_of c.cl_path ^ " is not part of the HXIR module") p)
	| TFunction tf -> lambda ctx tf (ty ()) p
	| TVar (v,init) when has_var_flag v VStatic ->
		(* a local static keeps its value between calls: a global, initialized once *)
		let id = ctx.next_id in
		ctx.next_id <- id + 1;
		Hashtbl.replace ctx.static_locals v.v_id id;
		Hashtbl.replace ctx.decls ("local static " ^ string_of_int id) (RGlobal id);
		let t = convert_type ctx p v.v_type in
		let init = match init with Some x -> to_json ctx (coerce ctx t (expr ctx x)) | None -> JNull in
		ctx.out <- ctx.out @ [JObject ["id",JInt id; "name",JString (var_name v.v_name ^ "_" ^ string_of_int id); "pos",pos_json ctx p;
			"tparams",JArray []; "kind",JString "global"; "t",ty_json t; "init",init; "mut",JBool (not (has_var_flag v VFinal))]];
		mk "block" CVoid p ["es",JArray []]
	| TVar (v,init) ->
		(* a recursive local function is typed as `var f = null; f = function ...`:
		   HXIR declares the variable without a value instead *)
		let init = match init,follow v.v_type with
			| Some {eexpr = TConst TNull},TFun _ -> None
			| _ -> init
		in
		let init = Option.map (fun x -> expr ctx x) init in
		let cv = declare ctx v in
		let init = Option.map (coerce ctx cv.vt) init in
		mk "varDecl" CVoid p ["v",var_json cv; "init",(match init with Some x -> to_json ctx x | None -> JNull)]
	| TBlock el -> block ctx el (ty_ctl ()) p
	| TIf (c,a,b) ->
		let t = ty_ctl () in
		let branch x = if t = CVoid then stmt ctx x else coerce ctx t (expr ctx x) in
		mk "ite" t p ["cond",to_json ctx (expr ctx c); "then",to_json ctx (branch a);
			"else",(match b with Some b -> to_json ctx (branch b) | None -> JNull)]
	| TWhile (c,body,NormalWhile) ->
		mk "while" CVoid p ["cond",to_json ctx (expr ctx c); "body",to_json ctx (stmt ctx body)]
	| TWhile (c,body,DoWhile) ->
		(* do body while (c)  ->  first = true; while (first || c) { first = false; body }
		   keeps `continue` meaning "test the condition next" *)
		let first = new_var ctx "first" CBool true in
		let cond = mk "binop" CBool p ["op",JString "or"; "a",to_json ctx (local first p); "b",to_json ctx (expr ctx c)] in
		let reset = mk "assign" CVoid p ["lhs",to_json ctx (local first p); "rhs",to_json ctx (const (`Bool false) CBool p)] in
		let body = mk "block" CVoid p ["es",tjson ctx [reset; stmt ctx body]] in
		mk "block" CVoid p ["es",tjson ctx [
			mk "varDecl" CVoid p ["v",var_json first; "init",to_json ctx (const (`Bool true) CBool p)];
			mk "while" CVoid p ["cond",to_json ctx cond; "body",to_json ctx body]]]
	| TSwitch sw ->
		let t = ty_ctl () in
		let subject = expr ctx sw.switch_subject in
		let branch x = if t = CVoid then stmt ctx x else coerce ctx t (expr ctx x) in
		let cases = List.map (fun c ->
			let values = List.map (fun v -> match (expr ctx v) with
				| { k = "const"; slots = ["c",c] } -> c
				| _ -> error "switch cases must be constants in HXIR" v.epos
			) c.case_patterns in
			JObject ["values",JArray values; "body",to_json ctx (branch c.case_expr)]
		) sw.switch_cases in
		let default = match sw.switch_default with
			| Some d -> to_json ctx (branch d)
			| None when t = CVoid && not sw.switch_exhaustive -> to_json ctx (mk "block" CVoid p ["es",JArray []])
			| None -> JNull
		in
		mk "switch" t p ["subject",to_json ctx subject; "cases",JArray cases; "default",default]
	| TTry (body,catches) ->
		let t = ty_ctl () in
		let branch x = if t = CVoid then stmt ctx x else coerce ctx t (expr ctx x) in
		let body = branch body in
		let hs = List.map (fun (v,h) ->
			let cv = { (declare ctx v) with mut = false } in
			Hashtbl.replace ctx.vars v.v_id cv;
			cv,branch h
		) catches in
		mk "tryCatch" t p ["body",to_json ctx body; "handlers",JArray (List.map (fun (v,h) -> JObject ["v",var_json v; "body",to_json ctx h]) hs)]
	| TReturn None -> mk "ret" CVoid p ["e",JNull]
	| TReturn (Some x) -> mk "ret" CVoid p ["e",to_json ctx (coerce ctx ctx.ret (expr ctx x))]
	| TBreak -> mk "brk" CVoid p []
	| TContinue -> mk "cont" CVoid p []
	| TThrow x -> mk "throw" CVoid p ["e",to_json ctx (expr ctx x)]
	| TEnumIndex x -> mk "enumIndex" CInt p ["e",to_json ctx (expr ctx x)]
	| TEnumParameter (x,ef,i) ->
		let x = expr ctx x in
		let d = match x.t with CInst (d,_) -> d | _ -> error "enum parameter of a non-enum" p in
		mk "enumParam" (ty ()) p ["e",to_json ctx x; "decl",JInt d; "ctor",JInt ef.ef_index; "index",JInt i]
	| TObjectDecl fl ->
		let t = ty () in
		let ft = match t with CAnon l -> l | _ -> [] in
		mk "objectDecl" t p ["fields",JArray (List.map (fun ((n,_,_),x) ->
			let x = expr ctx x in
			let x = match List.find_opt (fun (n',_,_,_) -> n' = n) ft with Some (_,t,_,_) -> coerce ctx t x | None -> x in
			JObject ["name",JString n; "e",to_json ctx x]) fl)]
	| TTypeExpr mt -> mk "typeRef" (CStatics (type_decl ctx mt p)) p ["decl",JInt (type_decl ctx mt p)]
	| TIdent s ->
		(* host tier: an identifier only the Haxe compiler knows (__define_feature__, `trace, ...) *)
		ctx.uses_host <- true;
		mk "foreign" (ty ()) p ["host",JString "haxe"; "ident",JString s]

(* `return` and `throw` fit any type: give them the type their context expects *)
and retype t e = match e.k with
	| "ret" | "throw" -> { e with t }
	| _ -> e

and binop ctx op a b t p =
	match op with
	| OpAssign ->
		let l = expr ctx a in
		mk "assign" CVoid p ["lhs",to_json ctx l; "rhs",to_json ctx (coerce ctx l.t (expr ctx b))]
	| OpAssignOp op ->
		let l = expr ctx a in
		let r = expr ctx b in
		let r = if op = OpAdd && l.t = CString then to_string ctx r else coerce ctx l.t r in
		let name = try binop_name op with Not_found -> error "this compound assignment is not supported by HXIR" p in
		mk "assignOp" CVoid p ["op",JString name; "lhs",to_json ctx l; "rhs",to_json ctx r]
	| _ ->
		let name = try binop_name op with Not_found -> error ("operator " ^ s_binop op ^ " is not supported by HXIR") p in
		let x = expr ctx a and y = expr ctx b in
		let x,y = match op with
			| OpAdd when t = CString -> to_string ctx x,to_string ctx y
			| OpDiv when base t = CFloat -> coerce ctx CFloat x,coerce ctx CFloat y
			| _ when base x.t = CFloat || base y.t = CFloat -> coerce ctx CFloat x,coerce ctx CFloat y
			| _ -> x,y
		in
		mk "binop" t p ["op",JString name; "a",to_json ctx x; "b",to_json ctx y]

(* ++ and --. As a statement they are a compound assignment; as a value the
   operand is read again (prefix) or saved first (postfix). *)
and incdec ctx op flag x p as_stmt =
	let l = expr ctx x in
	let one = match l.t with CFloat -> const (`Float "1") CFloat p | _ -> const (`Int "1") CInt p in
	let upd = mk "assignOp" CVoid p ["op",JString (if op = Increment then "add" else "sub"); "lhs",to_json ctx l; "rhs",to_json ctx one] in
	if as_stmt then upd
	else match flag with
	| Prefix -> mk "block" l.t p ["es",tjson ctx [upd; l]]
	| Postfix ->
		let tmp = new_var ctx "tmp" l.t false in
		mk "block" l.t p ["es",tjson ctx [mk "varDecl" CVoid p ["v",var_json tmp; "init",to_json ctx l]; upd; local tmp p]]

(* An expression whose value is dropped *)
and stmt ctx e = match e.eexpr with
	| TUnop ((Increment | Decrement) as op,flag,x) -> incdec ctx op flag x e.epos true
	| TBinop ((OpAssign | OpAssignOp _) as op,a,b) -> binop ctx op a b CVoid e.epos
	| TParenthesis x | TMeta (_,x) -> stmt ctx x
	| TBlock el -> block ctx el CVoid e.epos
	| _ -> expr ctx e

(* { var s = s; var i = i; if (i >= 0 && i < stringLength(s)) inside(stringCharAt(s,i)) else outside } *)
and char_at ctx s i inside outside t p =
	let s = expr ctx s and i = expr ctx i in
	let sv = new_var ctx "s" CString false and iv = new_var ctx "i" CInt false in
	let binop op a b = mk "binop" CBool p ["op",JString op; "a",to_json ctx a; "b",to_json ctx b] in
	let cond = binop "and" (binop "ge" (local iv p) (const (`Int "0") CInt p))
		(binop "lt" (local iv p) (intrinsic ctx "stringLength" [local sv p] CInt p)) in
	let c = intrinsic ctx "stringCharAt" [local sv p; local iv p] CChar p in
	mk "block" t p ["es",tjson ctx [
		mk "varDecl" CVoid p ["v",var_json sv; "init",to_json ctx s];
		mk "varDecl" CVoid p ["v",var_json iv; "init",to_json ctx i];
		mk "ite" t p ["cond",to_json ctx cond; "then",to_json ctx (inside c); "else",to_json ctx outside]]]

and block ctx el t p =
	let rec loop acc = function
		| [] -> List.rev acc
		| [x] when t <> CVoid -> List.rev (retype t (coerce ctx t (expr ctx x)) :: acc)
		| x :: rest -> loop (List.rev_append (block_stmt ctx x) acc) rest
	in
	mk "block" t p ["es",tjson ctx (loop [] el)]

(* A local function that calls itself is declared first and assigned after *)
and block_stmt ctx e = match e.eexpr with
	| TVar (v,Some ({eexpr = TFunction tf} as f)) when refers_to v tf.tf_expr ->
		let cv = { (declare ctx v) with mut = true } in
		Hashtbl.replace ctx.vars v.v_id cv;
		let fn = expr ctx f in
		[mk "varDecl" CVoid e.epos ["v",var_json cv; "init",JNull];
		 mk "assign" CVoid e.epos ["lhs",to_json ctx (local cv e.epos); "rhs",to_json ctx fn]]
	| _ -> [stmt ctx e]

and refers_to v e =
	let rec loop e = match e.eexpr with
		| TLocal v' when v' == v -> raise Exit
		| _ -> Type.iter loop e
	in
	try loop e; false with Exit -> true

(* Function bodies: a non-void body ends in a value, a return or an unreachable throw *)
and func_body ctx (body : texpr) r =
	let b = match body.eexpr with
		| TBlock el -> expr ctx { body with etype = ctx.com.basic.tvoid; eexpr = TBlock el }
		| _ -> stmt ctx body
	in
	if r = CVoid then b
	else
		let es = match b with { k = "block"; slots = ["es",JArray es] } -> es | _ -> [to_json ctx b] in
		let ends_with_exit = match List.rev es with
			| JObject (("k",JString ("ret" | "throw")) :: _) :: _ -> true
			| _ -> false
		in
		let es = if ends_with_exit then
				(match List.rev es with
				| JObject (("k",k) :: ("t",_) :: rest) :: before -> List.rev (JObject (("k",k) :: ("t",ty_json r) :: rest) :: before)
				| _ -> es)
			else es @ [to_json ctx (unreachable ctx r body.epos)]
		in
		mk "block" r body.epos ["es",JArray es]

and lambda ctx tf t p =
	let params = List.map (fun (v,_) -> declare ctx v) tf.tf_args in
	let r = convert_type ctx p tf.tf_type in
	let saved = ctx.ret in
	ctx.ret <- r;
	let body = func_body ctx tf.tf_expr r in
	ctx.ret <- saved;
	mk "lambda" t p ["params",JArray (params_json ctx tf params); "ret",ty_json r; "body",to_json ctx body]

(* optional parameters, with their default values *)
and params_json ctx (tf : tfunc) cvs =
	List.map2 (fun (_,def) cv -> match var_json cv,def with
		| JObject l,Some { eexpr = TConst TNull } -> JObject (l @ ["opt",JBool true])
		| JObject l,Some e -> JObject (l @ ["opt",JBool true; "default",to_json ctx (coerce ctx cv.vt (expr ctx e))])
		| j,_ -> j
	) tf.tf_args cvs

and field ctx e x fa p =
	let ty () = convert_type ctx p e.etype in
	match fa with
	| FInstance ({cl_path = ([],"String")},_,{cf_name = "length"}) ->
		intrinsic ctx "stringLength" [expr ctx x] CInt p
	| FInstance ({cl_path = ([],"Array")},_,{cf_name = "length"}) ->
		intrinsic ctx "arrayLength" [expr ctx x] CInt p
	| FInstance (c,_,cf) when is_var cf ->
		(match find_member ctx member_vars cf c with
		| Some (d,i) -> mk "field" (ty ()) p ["e",to_json ctx (expr ctx x); "decl",JInt d; "index",JInt i]
		| None ->
			(match extern_owner ctx c with
			| Some oc -> extern_member ctx "externField" oc cf.cf_name false (Some (expr ctx x)) [] [] (ty ()) p
			| None -> error ("field " ^ key_of c.cl_path ^ "." ^ cf.cf_name ^ " is not part of the HXIR module") p))
	| FInstance (c,_,cf) | FClosure (Some (c,_),cf) when extern_owner ctx c <> None && find_member ctx member_methods cf c = None ->
		(* a method of a host class as a value *)
		extern_member ctx "externField" (Option.get (extern_owner ctx c)) cf.cf_name false (Some (expr ctx x)) [] [] (ty ()) p
	| FInstance (_,_,cf) ->
		error ("method values (" ^ cf.cf_name ^ ") are not supported by HXIR; call the method or wrap it in a function") p
	| FStatic (c,cf) when outside ctx c ->
		extern_member ctx "externField" c cf.cf_name true None [] [] (ty ()) p
	| FStatic (c,cf) ->
		(match cf.cf_kind with
		| Method _ ->
			let d = decl_id ctx (field_key c cf) p in
			let targs = infer_targs ctx p (field_tparams c cf) cf.cf_type e.etype [] in
			mk "declRef" (ty ()) p ["decl",JInt d; "targs",JArray (List.map ty_json targs)]
		| Var _ ->
			(match Hashtbl.find_opt ctx.decls (field_key c cf) with
			| Some (RGlobal d) -> mk "global" (ty ()) p ["decl",JInt d]
			| _ -> error ("static variable " ^ field_key c cf ^ " is not part of the HXIR module") p))
	| FEnum (en,ef) ->
		let d = type_decl ctx (TEnumDecl en) p in
		let t = ty () in
		(match t with
		| CInst (_,targs) -> mk "construct" t p ["decl",JInt d; "ctor",JInt ef.ef_index; "targs",JArray (List.map ty_json targs); "args",JArray []]
		| _ -> error ("constructor " ^ ef.ef_name ^ " with arguments must be called") p)
	| FAnon { cf_name = n } | FDynamic n ->
		(* dyn tier: a field looked up by name *)
		mk "dynField" (ty ()) p ["e",to_json ctx (expr ctx x); "name",JString n]
	| FClosure _ -> error "method values are not supported by HXIR; wrap the call in a function" p

and call ctx e f args p =
	let ty () = convert_type ctx p e.etype in
	let args1 () = List.map (expr ctx) args in
	match f.eexpr,args with
	| TField (_,FStatic ({cl_path = ([],"Sys")},{cf_name = "println"})),[x] ->
		intrinsic ctx "println" [to_string ctx (expr ctx (strip_cast x))] CVoid p
	| TField (_,FStatic ({cl_path = ([],"Std")},{cf_name = "string"})),[x] ->
		(* a Haxe String may be null, which Std.string prints *)
		let x = expr ctx (strip_cast x) in
		if x.t = CString then (ctx.uses_dyn <- true; intrinsic ctx "dynToString" [x] CString p) else to_string ctx x
	| TField (_,FStatic ({cl_path = ([],"Std")},{cf_name = "int"})),[x] ->
		intrinsic ctx "floatToInt" [coerce ctx CFloat (expr ctx x)] CInt p
	(* HXIR's stringCharAt needs an index in range; Haxe gives null or "" outside *)
	| TField (s,FInstance ({cl_path = ([],"String")},_,{cf_name = "charCodeAt"})),[i] ->
		let t = ty () in
		let outside = match t with CNull _ -> ctx.uses_dyn <- true; mk "null" t p [] | _ -> error "unexpected String.charCodeAt type" p in
		char_at ctx s i (fun c -> coerce ctx t (intrinsic ctx "charToInt" [c] CInt p)) outside t p
	| TField (s,FInstance ({cl_path = ([],"String")},_,{cf_name = "charAt"})),[i] ->
		char_at ctx s i (fun c -> intrinsic ctx "charToString" [c] CString p) (const (`String "") CString p) CString p
	| TField (a,FInstance ({cl_path = ([],"Array")},_,{cf_name = "push"})),[x] ->
		let a = expr ctx a in
		let el = match a.t with CArray t -> t | _ -> CDyn in
		(* Haxe's push returns the new length; HXIR's returns nothing *)
		if ty () <> CInt then error "unexpected Array.push type" p;
		mk "block" CInt p ["es",tjson ctx [intrinsic ctx "arrayPush" [a; coerce ctx el (expr ctx x)] CVoid p;
			intrinsic ctx "arrayLength" [a] CInt p]]
	| TConst TSuper,_ ->
		(* super(args): run the superclass constructor on this *)
		(match follow f.etype,ctx.this_var with
		| TInst (sc,params),Some this ->
			let ctor_t = match ctor_of sc with Some cf -> apply_params sc.cl_params params cf.cf_type | None -> t_dynamic in
			mk "ctorCall" CVoid p ["recv",to_json ctx (local this p); "decl",JInt (obj_decl ctx sc p);
				"targs",JArray (List.map (fun t -> ty_json (convert_type ctx p t)) params);
				"args",tjson ctx (coerce_params ctx ctor_t (args1 ()))]
		| _ -> error "super outside a constructor" p)
	| TField ({eexpr = TConst TSuper},FInstance (c,_,cf)),_ ->
		(* super.m(args): call the superclass implementation, without dispatch *)
		(match find_member ctx member_methods cf c,ctx.this_var with
		| Some (d,i),Some this ->
			let targs = infer_targs ctx p (List.map (fun ttp -> ttp.ttp_class) cf.cf_params) cf.cf_type f.etype [] in
			mk "directCall" (ty ()) p ["recv",to_json ctx (local this p); "decl",JInt d; "method",JInt i;
				"targs",JArray (List.map ty_json targs); "args",tjson ctx (coerce_params ctx f.etype (args1 ()))]
		| None,Some this when extern_owner ctx c <> None ->
			(* super.m() of a host class *)
			let targs = infer_targs ctx p (List.map (fun ttp -> ttp.ttp_class) cf.cf_params) cf.cf_type f.etype [] in
			let e = extern_member ~fty:(convert_type ctx p f.etype) ctx "externCall" (Option.get (extern_owner ctx c)) cf.cf_name false (Some (local this p)) targs (coerce_params ctx f.etype (args1 ())) (ty ()) p in
			{ e with slots = e.slots @ ["super",JBool true] }
		| _ -> error ("super." ^ cf.cf_name ^ " is not part of the HXIR module") p)
	| TField (obj,FInstance (c,pl,cf)),_ when not (is_var cf) && is_obj_class ctx c ->
		(* obj tier: dispatch on the receiver's class *)
		(match find_member ctx member_methods cf c with
		| Some (d,i) ->
			let targs = infer_targs ctx p (List.map (fun ttp -> ttp.ttp_class) cf.cf_params) cf.cf_type f.etype [] in
			(* a receiver typed by a type parameter does not tell the class arguments: give them *)
			let cargs = match follow obj.etype,member_args cf c pl with
				| TInst ({cl_kind = KTypeParameter _},_),Some cpl -> ["cargs",JArray (List.map (fun t -> ty_json (convert_type ctx p t)) cpl)]
				| _ -> []
			in
			mk "virtCall" (ty ()) p (["recv",to_json ctx (expr ctx obj); "decl",JInt d; "method",JInt i;
				"targs",JArray (List.map ty_json targs)] @ cargs @ ["args",tjson ctx (coerce_params ctx f.etype (args1 ()))])
		| None ->
			(match extern_owner ctx c with
			| Some oc ->
				let targs = infer_targs ctx p (List.map (fun ttp -> ttp.ttp_class) cf.cf_params) cf.cf_type f.etype [] in
				extern_member ~fty:(convert_type ctx p f.etype) ctx "externCall" oc cf.cf_name false (Some (expr ctx obj)) targs (coerce_params ctx f.etype (args1 ())) (ty ()) p
			| None -> error ("method " ^ key_of c.cl_path ^ "." ^ cf.cf_name ^ " is not part of the HXIR module") p))
	| TField (_,FStatic (c,cf)),_ when not (is_var cf) && Hashtbl.mem ctx.decls (field_key c cf) ->
		let d = decl_id ctx (field_key c cf) p in
		let targs = infer_targs ctx p (field_tparams c cf) cf.cf_type f.etype [] in
		mk "callDecl" (ty ()) p ["decl",JInt d; "targs",JArray (List.map ty_json targs); "args",tjson ctx (coerce_params ctx f.etype (args1 ()))]
	| TField (obj,FInstance (c,params,cf)),_ when (match cf.cf_kind with Method _ -> true | _ -> false) && Hashtbl.mem ctx.decls (field_key c cf) ->
		let d = decl_id ctx (field_key c cf) p in
		let known = List.map2 (fun ttp t -> ttp.ttp_class,t) c.cl_params params in
		let targs = infer_targs ctx p (field_tparams c cf) cf.cf_type f.etype known in
		let this = expr ctx obj in
		mk "callDecl" (ty ()) p ["decl",JInt d; "targs",JArray (List.map ty_json targs); "args",tjson ctx (this :: coerce_params ctx f.etype (args1 ()))]
	| TField (_,FEnum (en,ef)),_ ->
		let d = type_decl ctx (TEnumDecl en) p in
		(match ty () with
		| CInst (_,targs) as t ->
			mk "construct" t p ["decl",JInt d; "ctor",JInt ef.ef_index; "targs",JArray (List.map ty_json targs); "args",tjson ctx (coerce_params ctx f.etype (args1 ()))]
		| _ -> error ("enum " ^ key_of en.e_path ^ " has an unexpected type") p)
	| TField (_,FStatic (c,cf)),_ when outside ctx c ->
		(* host tier: a static function the host provides *)
		let targs = infer_targs ctx p (List.map (fun ttp -> ttp.ttp_class) cf.cf_params) cf.cf_type f.etype [] in
		extern_member ~fty:(convert_type ctx p f.etype) ctx "externCall" c cf.cf_name true None targs (coerce_params ctx f.etype (args1 ())) (ty ()) p
	| TField (obj,FInstance (c,params,cf)),_ when not (is_var cf) && extern_owner ctx c <> None && find_member ctx member_methods cf c = None ->
		(* host tier: a method of a host class (String, Array, haxe.ds.StringMap, ...) *)
		let known = List.map2 (fun ttp t -> ttp.ttp_class,t) c.cl_params params in
		let targs = infer_targs ctx p (List.map (fun ttp -> ttp.ttp_class) cf.cf_params) cf.cf_type f.etype known in
		extern_member ~fty:(convert_type ctx p f.etype) ctx "externCall" (Option.get (extern_owner ctx c)) cf.cf_name false (Some (expr ctx obj)) targs (coerce_params ctx f.etype (args1 ())) (ty ()) p
	| TField (_,(FStatic (c,cf) | FInstance (c,_,cf))),_ ->
		error ("calls to " ^ key_of c.cl_path ^ "." ^ cf.cf_name ^ " are not supported by HXIR") p
	| _ ->
		let fn = expr ctx f in
		mk "call" (ty ()) p ["f",to_json ctx fn; "args",tjson ctx (coerce_params ctx f.etype (args1 ()))]

and coerce_params ctx fty args = match follow fty with
	| TFun (ps,_) when List.length ps = List.length args ->
		List.map2 (fun (_,_,t) a -> match follow t with TAbstract ({a_path = ([],"Float")},[]) -> coerce ctx CFloat a | _ -> a) ps args
	| _ -> args

and strip_cast e = match e.eexpr with
	| TCast (x,None) | TParenthesis x | TMeta (_,x) -> strip_cast x
	| _ -> e

(* Declarations *)

let is_user_module com (m : module_def) =
	m.m_extra.m_kind = MCode &&
	(match com.Common.class_paths#scope_of (Path.UniqueKey.lazy_path m.m_extra.m_file) with
		| Some ClassPath.User -> true
		| _ -> false)

let is_inline_var cf = match cf.cf_kind with Var { v_read = AccInline } -> true | _ -> false

let emit ctx id name p tparams kind_fields =
	ctx.out <- ctx.out @ [JObject (["id",JInt id; "name",JString name; "pos",pos_json ctx p;
		"tparams",JArray (List.map (fun c -> JString (snd c.cl_path)) tparams)] @ kind_fields)]

(* Attributes in the haxe namespace keep what only Haxe needs to give the program back as
   it was (type paths, the class that holds a static): other backends ignore them *)
(* metadata (@:keep, @:native, ...): later phases of the compiler read it; arguments as source.
   @:value only shows default values in display *)
let meta_attr ml =
	let ml = List.filter (fun (m,_,_) -> m <> Meta.Value) ml in
	if ml = [] then [] else ["haxe:meta",JArray (List.map (fun (m,args,_) ->
		JObject ["name",JString (Meta.to_string m); "args",JArray (List.map (fun e -> JString (Ast.Printer.s_expr e)) args)]) ml)]
let attrs_json l = if l = [] then [] else ["attrs",JObject l]
let path_attr ?(extra=[]) mt =
	let ti = t_infos mt in
	["attrs",JObject (["haxe:path",JString (key_of ti.mt_path); "haxe:module",JString (key_of ti.mt_module.m_path)] @ extra @ meta_attr ti.mt_meta)]
let owner_attr c cf = ["attrs",JObject (["haxe:owner",JString (key_of c.cl_path); "haxe:name",JString cf.cf_name] @ access_attrs cf @ meta_attr cf.cf_meta)]

let with_tparams ctx tps f =
	let saved = ctx.tparams in
	ctx.tparams <- tps;
	let r = (try f () with e -> ctx.tparams <- saved; raise e) in
	ctx.tparams <- saved;
	r

let func_decl ?(attrs=[]) ctx id name p tps this (tf : tfunc) =
	with_tparams ctx tps (fun () ->
		ctx.this_var <- this;
		let params = List.map (fun (v,_) -> declare ctx v) tf.tf_args in
		let r = convert_type ctx p tf.tf_type in
		ctx.ret <- r;
		let body = func_body ctx tf.tf_expr r in
		ctx.this_var <- None;
		let params = (match this with Some v -> [var_json v] | None -> []) @ params_json ctx tf params in
		emit ctx id name p tps (["kind",JString "func"; "params",JArray params; "ret",ty_json r; "body",to_json ctx body] @ attrs)
	)

(* A class stays a record (core tier) when nothing of it is lost: not in a hierarchy, plain
   fields without initial values, no methods, and a constructor, if any, that takes the fields
   in order. Everything else is an obj-tier class. *)
let is_record c =
	let plain cf = cf.cf_expr = None && match cf.cf_kind with
		| Var { v_read = AccNormal; v_write = AccNormal } -> true
		| Var { v_read = AccNormal; v_write = AccNever | AccCtor } -> has_class_field_flag cf CfFinal
		| _ -> false
	in
	let vars = List.filter is_var c.cl_ordered_fields in
	List.for_all plain c.cl_ordered_fields &&
	match c.cl_constructor with
	| None -> true
	| Some { cf_params = []; cf_expr = Some { eexpr = TFunction tf } } ->
		let assigns = match tf.tf_expr.eexpr with TBlock el -> el | _ -> [tf.tf_expr] in
		List.length tf.tf_args = List.length vars && List.length assigns = List.length vars &&
		List.for_all2 (fun cf ((v,def),e) -> def = None && match e.eexpr with
			| TBinop (OpAssign,{eexpr = TField ({eexpr = TConst TThis},FInstance (_,_,cf'))},{eexpr = TLocal v'}) -> cf' == cf && v' == v
			| _ -> false
		) vars (List.combine tf.tf_args assigns)
	| Some _ -> false

let new_ctx com = {
	com; next_id = 0; next_var = 0;
	decls = Hashtbl.create 0; vars = Hashtbl.create 0; static_locals = Hashtbl.create 0;
	files = Hashtbl.create 0; file_list = []; out = [];
	tparams = []; this_var = None; ret = CVoid;
	anons = []; typedefs = []; abstracts = []; uses_dyn = false;
	inside = Hashtbl.create 0; exts = Hashtbl.create 0; uses_host = false;
}

(* 1. ids for every declaration, so that bodies can refer to any of them *)
let register ctx types =
	let fresh () = let i = ctx.next_id in ctx.next_id <- i + 1; i in
	List.iter (fun mt -> Hashtbl.replace ctx.inside (t_infos mt).mt_path ()) types;
	let extended = Hashtbl.create 0 in
	List.iter (function
		| TClassDecl c ->
			(match c.cl_super with Some (s,_) -> Hashtbl.replace extended s.cl_path () | None -> ());
			List.iter (fun (i,_) -> Hashtbl.replace extended i.cl_path ()) c.cl_implements
		| _ -> ()
	) types;
	List.iter (fun mt -> match mt with
		| TEnumDecl en -> Hashtbl.add ctx.decls (key_of en.e_path) (REnum (fresh ()))
		| TClassDecl c when has_class_flag c CExtern -> ()
		| TClassDecl c ->
			let key = key_of c.cl_path in
			let vars = List.filter (fun cf -> is_var cf && is_physical_var_field cf) c.cl_ordered_fields in
			let methods = List.filter (fun cf -> not (is_var cf)) c.cl_ordered_fields in
			let iface = has_class_flag c CInterface in
			if iface || c.cl_super <> None || c.cl_implements <> [] || Hashtbl.mem extended c.cl_path || not (is_record c) then begin
				let d = fresh () in
				Hashtbl.add ctx.decls key (if iface then RIface (d,methods) else RClass (d,vars,methods));
				if c.cl_constructor <> None then Hashtbl.add ctx.decls (key ^ ".new") (RCtor (fresh ()))
			end else if vars <> [] || methods <> [] || c.cl_constructor <> None then begin
				Hashtbl.add ctx.decls key (RRecord (fresh (),vars))
			end else
				(* only statics, or nothing at all: still a type that can be named *)
				Hashtbl.add ctx.decls key (RNamespace (fresh ()));
			List.iter (fun cf ->
				match cf.cf_kind,cf.cf_expr with
				| Method _,Some _ -> Hashtbl.add ctx.decls (field_key c cf) (RFunc (fresh ()))
				| Method _,None -> ()
				| Var _,_ when is_static c cf && is_physical_var_field cf ->
					Hashtbl.add ctx.decls (field_key c cf) (RGlobal (fresh ()))
				| Var _,_ -> ()
			) (c.cl_ordered_statics @ c.cl_ordered_fields);
			if c.cl_init <> None then Hashtbl.add ctx.decls (key ^ ".__init__") (RFunc (fresh ()))
		| TTypeDecl _ | TAbstractDecl _ -> ()
	) types

let this_of ctx c p =
	with_tparams ctx (class_tparams c) (fun () ->
		new_var ctx "self" (convert_type ctx p (TInst (c,extract_param_types c.cl_params))) false)

(* an instance of a @:generic class says which: typing elsewhere reuses it instead of making it again *)
let class_attrs ctx c =
	let extra = match c.cl_kind with
		| KGenericInstance (base,tl) ->
			["haxe:genericOf",JObject ["decl",JInt (type_decl ctx (TClassDecl base) c.cl_pos);
				"args",JArray (List.map (fun t -> ty_json (convert_type ctx c.cl_pos t)) tl)]]
		(* the class that holds the module-level fields of its module *)
		| KModuleFields _ -> ["haxe:moduleFields",JBool true]
		| _ -> []
	in
	(* properties without storage are only Haxe declarations: their accessors are methods *)
	let props = List.filter_map (fun (static,cf) ->
		if is_var cf && not (is_physical_var_field cf) then
			Some (JObject (["name",JString cf.cf_name; "t",ty_json (convert_type ctx cf.cf_pos cf.cf_type)] @
				(if static then ["static",JBool true] else []) @ access_attrs cf @ meta_attr cf.cf_meta))
		else None
	) (List.map (fun cf -> true,cf) c.cl_ordered_statics @ List.map (fun cf -> false,cf) c.cl_ordered_fields) in
	path_attr ~extra:(extra @ (if props = [] then [] else ["haxe:properties",JArray props])) (TClassDecl c)

(* obj tier: classes and interfaces *)
let class_decl ctx id c vars methods =
	let p = c.cl_pos in
	let tps = class_tparams c in
	with_tparams ctx tps (fun () ->
		let tref (s,pl) = JObject ["decl",JInt (obj_decl ctx s p); "args",JArray (List.map (fun t -> ty_json (convert_type ctx p t)) pl)] in
		let fn_t cf = ty_json (convert_type ctx cf.cf_pos cf.cf_type) in
		if has_class_flag c CInterface then begin
			List.iter (fun cf -> if is_var cf then error "interface variables are not supported by HXIR" cf.cf_pos) c.cl_ordered_fields;
			emit ctx id (snd c.cl_path) p tps (class_attrs ctx c @ ["kind",JString "interface"; "extends",JArray (List.map tref c.cl_implements);
				"methods",JArray (List.map (fun cf ->
					if cf.cf_params <> [] then error "generic interface methods are not supported by HXIR" cf.cf_pos;
					JObject (["name",JString cf.cf_name; "t",fn_t cf] @ attrs_json (meta_attr cf.cf_meta))) methods)])
		end else begin
			let fields = List.map (fun f ->
				let t = convert_type ctx f.cf_pos f.cf_type in
				JObject (["name",JString f.cf_name; "t",ty_json t] @ attrs_json (access_attrs f @ meta_attr f.cf_meta) @
					(if has_class_field_flag f CfFinal then [] else ["mut",JBool true]) @
					(match f.cf_expr with Some init -> ["init",to_json ctx (coerce ctx t (expr ctx init))] | None -> []))
			) vars in
			let methods = List.map (fun cf ->
				JObject (["name",JString cf.cf_name] @
					(match Hashtbl.find_opt ctx.decls (field_key c cf) with
					| Some (RFunc d) -> ["decl",JInt d]
					| _ -> ["decl",JNull; "t",fn_t cf] @ attrs_json (meta_attr cf.cf_meta)) @
					(if has_class_field_flag cf CfOverride then ["override",JBool true] else []))
			) methods in
			emit ctx id (snd c.cl_path) p tps (class_attrs ctx c @ ["kind",JString "class";
				"super",(match c.cl_super with Some x -> tref x | None -> JNull);
				"interfaces",JArray (List.map tref c.cl_implements);
				"fields",JArray fields; "methods",JArray methods;
				"ctor",(match Hashtbl.find_opt ctx.decls (key_of c.cl_path ^ ".new") with Some (RCtor d) -> JInt d | _ -> JNull)])
		end)

let global_decl ctx id name c cf =
	with_tparams ctx [] (fun () ->
		let t = convert_type ctx cf.cf_pos cf.cf_type in
		let init = match cf.cf_expr with Some e -> to_json ctx (coerce ctx t (expr ctx e)) | None -> JNull in
		emit ctx id name cf.cf_pos [] (owner_attr c cf @ ["kind",JString "global"; "t",ty_json t; "init",init] @
			(if has_class_field_flag cf CfFinal then [] else ["mut",JBool true])))

(* 2. the declarations of one type. `attempt` runs one declaration: the writer lets errors
   through, the coverage report counts them and goes on *)
let emit_type ctx name_of attempt mt = match mt with
	| TEnumDecl en ->
		attempt en.e_module (fun () ->
			let id = match Hashtbl.find ctx.decls (key_of en.e_path) with REnum d -> d | _ -> die "" __LOC__ in
			let tps = List.map (fun ttp -> ttp.ttp_class) en.e_params in
			with_tparams ctx tps (fun () ->
				let ctors = List.map (fun n ->
					let ef = PMap.find n en.e_constrs in
					let fargs = match follow ef.ef_type with TFun (a,_) -> a | _ -> [] in
					let args = List.map (fun (_,_,t) -> ty_json (convert_type ctx ef.ef_pos t)) fargs in
					(* Haxe also knows the arguments' names and which are optional *)
					let opt = List.concat (List.mapi (fun i (_,o,_) -> if o then [JInt i] else []) fargs) in
					let attrs = (if fargs = [] then [] else ["haxe:argNames",JArray (List.map (fun (n,_,_) -> JString n) fargs)]) @
						(if opt = [] then [] else ["haxe:opt",JArray opt]) @ meta_attr ef.ef_meta in
					ef.ef_index,JObject (["name",JString n; "args",JArray args] @ attrs_json attrs)
				) en.e_names in
				let ctors = List.map snd (List.sort compare ctors) in
				emit ctx id (snd en.e_path) en.e_pos tps (path_attr mt @ ["kind",JString "enum"; "ctors",JArray ctors])))
	| TClassDecl c when has_class_flag c CExtern ->
		(* host tier: an extern class is the host's; the module refers to it by path *)
		attempt c.cl_module (fun () -> ignore (ext_decl ctx mt))
	| TClassDecl c ->
		let m = c.cl_module in
		(match Hashtbl.find_opt ctx.decls (key_of c.cl_path) with
		| Some (RRecord (rid,fields)) ->
			attempt m (fun () ->
				let tps = class_tparams c in
				with_tparams ctx tps (fun () ->
					emit ctx rid (snd c.cl_path) c.cl_pos tps (class_attrs ctx c @ ["kind",JString "record"; "fields",JArray (List.map (fun f ->
						JObject (["name",JString f.cf_name; "t",ty_json (convert_type ctx f.cf_pos f.cf_type)] @
							attrs_json (access_attrs f @ meta_attr f.cf_meta) @
							(if has_class_field_flag f CfFinal then [] else ["mut",JBool true]))
					) fields)])))
		| Some (RClass (id,vars,methods)) ->
			attempt m (fun () -> class_decl ctx id c vars methods);
			(match c.cl_constructor with
			| Some ({ cf_expr = Some { eexpr = TFunction tf } } as cf) ->
				attempt m (fun () ->
					let id = decl_id ctx (key_of c.cl_path ^ ".new") cf.cf_pos in
					func_decl ~attrs:(attrs_json (meta_attr cf.cf_meta)) ctx id (snd c.cl_path ^ "_new") cf.cf_pos (class_tparams c) (Some (this_of ctx c cf.cf_pos)) tf)
			| _ -> ())
		| Some (RIface (id,methods)) -> attempt m (fun () -> class_decl ctx id c [] methods)
		| Some (RNamespace id) -> attempt m (fun () -> emit ctx id (snd c.cl_path) c.cl_pos [] (class_attrs ctx c @ ["kind",JString "namespace"]))
		| _ -> ());
		List.iter (fun cf -> match cf.cf_kind,cf.cf_expr with
			| Method _,Some { eexpr = TFunction tf } ->
				attempt m (fun () ->
					let id = decl_id ctx (field_key c cf) cf.cf_pos in
					let static = is_static c cf in
					let this = if static then None else Some (this_of ctx c cf.cf_pos) in
					func_decl ~attrs:(if static then owner_attr c cf else attrs_json (meta_attr cf.cf_meta)) ctx id (name_of c cf) cf.cf_pos (field_tparams c cf) this tf)
			| Method _,_ when has_class_flag c CInterface || has_class_field_flag cf CfAbstract -> ()
			| Method _,_ -> attempt m (fun () -> error ("method " ^ cf.cf_name ^ " has no body") cf.cf_pos)
			| Var _,_ ->
				(match Hashtbl.find_opt ctx.decls (field_key c cf) with
				| Some (RGlobal id) -> attempt m (fun () -> global_decl ctx id (name_of c cf) c cf)
				| _ -> ())
		) (c.cl_ordered_statics @ c.cl_ordered_fields);
		(* __init__: code Haxe runs when the program starts, before main *)
		(match c.cl_init with
		| Some ({ cf_expr = Some e } as cf) ->
			attempt m (fun () ->
				let id = decl_id ctx (key_of c.cl_path ^ ".__init__") cf.cf_pos in
				let tf = { tf_args = []; tf_type = ctx.com.basic.tvoid; tf_expr = e } in
				func_decl ~attrs:["attrs",JObject ["haxe:init",JString (key_of c.cl_path)]] ctx id (snd c.cl_path ^ "___init__") e.epos [] None tf)
		| _ -> ())
	| _ -> ()

(* `-D hxir-partial`: a step towards writing all of Haxe. Only the modules whose declarations
   all convert are written; the module refers to the others as extern declarations, and Haxe
   reads those from source. Without it, the first declaration that does not convert stops. *)
let write com file =
	let partial = Common.external_defined com "hxir-partial" in
	let main_module = match com.main.main_path with Some p -> p | None -> error "--hxir-out needs -main" null_pos in
	(* an instance of a @:generic class gets a module of its own while typing: it belongs to the
	   module if its generic class does *)
	let is_user mt = is_user_module com (t_infos mt).mt_module || (match mt with
		| TClassDecl { cl_kind = KGenericInstance (c,_) } -> is_user_module com c.cl_module
		| _ -> false) in
	let user = List.filter is_user com.types in
	(* with a module-level main, the main class is the module's fields class *)
	let main_path =
		let has_main path = List.exists (function TClassDecl c -> c.cl_path = path && PMap.mem "main" c.cl_statics | _ -> false) user in
		if has_main main_module then main_module
		else match List.find_opt (function TClassDecl c -> is_module_fields_class c && c.cl_module.m_path = main_module | _ -> false) user with
			| Some (TClassDecl c) -> c.cl_path
			| _ -> main_module
	in
	let name_of c cf = if c.cl_path = main_path then cf.cf_name else snd c.cl_path ^ "_" ^ cf.cf_name in
	(* typedefs, abstracts and the module's own extern classes are not declarations yet: a module
	   that has them stays in source *)
	let excluded = Hashtbl.create 0 in
	if partial then List.iter (fun mt -> match mt with
		| TTypeDecl _ | TAbstractDecl _ -> let m = (t_infos mt).mt_module in Hashtbl.replace excluded m.m_path "has a typedef or an abstract"
		| TClassDecl c when has_class_flag c CExtern -> Hashtbl.replace excluded c.cl_module.m_path "has an extern class"
		| _ -> ()) user;
	let rec attempt () =
		(* an instance of a @:generic class goes with the module of its class *)
		let out mt = Hashtbl.mem excluded (t_infos mt).mt_module.m_path || (match mt with
			| TClassDecl { cl_kind = KGenericInstance (base,_) } -> Hashtbl.mem excluded base.cl_module.m_path
			| _ -> false) in
		let types = List.filter (fun mt -> not (out mt)) user in
		let ctx = new_ctx com in
		register ctx types;
		let failed = ref false in
		let run (m : module_def) f =
			if not partial then f ()
			else if not (Hashtbl.mem excluded m.m_path) then
				(try f () with Error.Error err ->
					failed := true;
					Hashtbl.replace excluded m.m_path (Error.error_msg err.err_message))
		in
		List.iter (emit_type ctx name_of run) types;
		(* without a module, its declarations become extern: try again until nothing more fails *)
		if !failed then attempt () else ctx
	in
	let ctx = attempt () in
	if partial then begin
		let ch = open_out_bin (file ^ ".excluded.txt") in
		Hashtbl.iter (fun path why -> Printf.fprintf ch "%s\t%s\n" (s_type_path path) why) excluded;
		close_out ch
	end;
	let entry = match Hashtbl.find_opt ctx.decls (key_of main_path ^ ".main") with
		| Some (RFunc d) -> JInt d
		| _ when partial -> JNull
		| _ -> error "the main class has no static main function" null_pos
	in
	let uses_obj = Hashtbl.fold (fun _ r acc -> acc || (match r with RClass _ | RIface _ | RGlobal _ -> true | _ -> false)) ctx.decls false in
	let uses = (if uses_obj then [JString "obj"] else []) @ (if ctx.uses_dyn then [JString "dyn"] else []) @ (if ctx.uses_host then [JString "host"] else []) in
	let json = JObject [
		"hxir",JString "0.4"; "module",JString (snd main_module); "tier",JString "high"; "lowered",JArray [];
		"uses",JArray uses;
		(* Profile: what Haxe leaves to the target stays with the target when Haxe reads the module back *)
		"profile",JObject ["floatToString",JString "host"];
		"files",JArray (List.map (fun f -> JString f) ctx.file_list); "entry",entry; "decls",JArray ctx.out] in
	let ch = open_out_bin file in
	output_string ch (string_of_json json);
	close_out ch

(* Coverage: `-D hxir-coverage=<file>`.
   Tries to convert every declaration of every typed module (the standard
   library included) and writes how many could be expressed in HXIR, with the
   reasons for the rest. Nothing stops at the first error, so the report shows
   what HXIR still has to grow to carry all of Haxe. *)
let coverage com file =
	let ctx = new_ctx com in
	let reasons = Hashtbl.create 0 in
	let modules = Hashtbl.create 0 in
	let totals = Hashtbl.create 0 in
	let reason_of = function
		| Error.Error err ->
			let s = Error.error_msg err.err_message in
			let s = if ExtString.String.starts_with s "[hxir-out] " then String.sub s 11 (String.length s - 11) else s in
			(* group by the general reason, not by the name it mentions *)
			let s = (try String.sub s 0 (String.index s '(') with Not_found -> s) in
			String.trim s, Some err.err_pos
		| e -> "internal: " ^ Printexc.to_string e, None
	in
	let bump tbl k ok =
		let (o,n) = try Hashtbl.find tbl k with Not_found -> (0,0) in
		Hashtbl.replace tbl k ((if ok then o + 1 else o),n + 1)
	in
	let kind_of m = if is_user_module com m then "user" else "std" in
	let attempt (m : module_def) f =
		let key = s_type_path m.m_path in
		let ok = (try f (); true with e ->
			let r,p = reason_of e in
			let (n,ex) = try Hashtbl.find reasons r with Not_found -> (0,None) in
			Hashtbl.replace reasons r (n + 1,(match ex with None -> p | x -> x));
			ctx.this_var <- None; ctx.tparams <- []; ctx.anons <- []; ctx.typedefs <- []; ctx.abstracts <- [];
			false) in
		ctx.out <- [];
		bump modules key ok;
		bump totals (kind_of m) ok
	in
	let types = List.filter (fun mt -> (t_infos mt).mt_module.m_extra.m_kind = MCode) com.types in
	register ctx types;
	List.iter (emit_type ctx (fun _ cf -> cf.cf_name) attempt) types;
	let buf = Buffer.create 4096 in
	let pct (o,n) = if n = 0 then 100. else 100. *. float_of_int o /. float_of_int n in
	let line fmt = Printf.ksprintf (fun s -> Buffer.add_string buf s; Buffer.add_char buf '\n') fmt in
	let all = Hashtbl.fold (fun _ (o,n) (a,b) -> (a + o,b + n)) totals (0,0) in
	line "HXIR coverage: %d / %d declarations (%.1f%%)" (fst all) (snd all) (pct all);
	List.iter (fun k -> match Hashtbl.find_opt totals k with
		| Some x -> line "  %-5s %d / %d (%.1f%%)" k (fst x) (snd x) (pct x)
		| None -> ()) ["user";"std"];
	line "";
	line "Reasons (count, reason, first example):";
	let rs = Hashtbl.fold (fun r (n,p) acc -> (n,r,p) :: acc) reasons [] in
	List.iter (fun (n,r,p) ->
		let ex = match p with Some p when p != null_pos -> Printf.sprintf "%s:%d" p.pfile (Lexer.get_error_line p) | _ -> "" in
		line "%6d  %s  [%s]" n r ex
	) (List.sort (fun (a,_,_) (b,_,_) -> compare b a) rs);
	line "";
	line "Modules (converted / total):";
	let ms = Hashtbl.fold (fun k x acc -> (k,x) :: acc) modules [] in
	List.iter (fun (k,(o,n)) -> line "%6d / %-6d %s" o n k) (List.sort compare ms);
	let ch = open_out_bin file in
	Buffer.output_buffer ch buf;
	close_out ch
