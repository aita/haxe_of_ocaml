(*
	Loader for HXIR (Haxe IR) modules.

	A .hxir file holds one HXIR-Core module, in JSON (the format of chir-lab's
	CHIR-Core, docs/chir-schema.json). HXIR is backend-neutral; this loader is the Haxe backend's reader.
	It accepts the high tier, which is close to the typed AST, so it only builds
	module_def / tclass / tenum / texpr values and registers the module. Parsing
	and typing are skipped: from here on the module is handled like any other
	typed module (filters, DCE, analyzer, generators).
*)
open Globals
open Ast
open Type
open Typecore
open Json

let error msg p = Error.raise_typing_error ("[hxir] " ^ msg) p

(* JSON helpers *)

let field j k = match j with
	| JObject l -> (try List.assoc k l with Not_found -> JNull)
	| _ -> JNull

let to_string j p = match j with JString s -> s | _ -> error "string expected" p
let to_int j p = match j with JInt i -> i | JFloat f -> int_of_float f | _ -> error "integer expected" p
let to_list j = match j with JArray l -> l | _ -> []

type decl =
	| DFunc of tclass_field
	| DRecord of tclass * tclass_field array
	| DEnum of tenum * tenum_field array
	(* obj tier *)
	| DClass of tclass * tclass_field array * tclass_field array (* own fields, own methods (interfaces too) *)
	| DGlobal of tclass_field
	(* host tier: a type Haxe already has (standard library, externs) *)
	| DExtern of module_type
	| DNamespace of tclass                 (* a class with only static members *)

type ctx = {
	tctx : typer;
	file : string;
	files : string array;
	decls : (int,decl) Hashtbl.t;
	vars : (int,tvar) Hashtbl.t;
	main_class : tclass;
	rt : tclass;
	unit : tenum;
	array_class : tclass;
	mutable params : type_params;
	host_floats : bool;                            (* profile floatToString = host: print floats as Haxe does *)
	owner_of : (int,tclass) Hashtbl.t;             (* the class that holds a static function or global *)
	mutable this_id : int option;                  (* the variable that is `this` in a method body *)
	mutable this_t : Type.t;
}

let pos ctx j = match j with
	| JArray [f;lo;hi] ->
		let f = to_int f null_pos in
		let file = if f < Array.length ctx.files then ctx.files.(f) else ctx.file in
		{ pfile = file; pmin = to_int lo null_pos; pmax = to_int hi null_pos }
	| _ -> { pfile = ctx.file; pmin = 0; pmax = 0 }

let find_decl ctx d p =
	try Hashtbl.find ctx.decls d with Not_found -> error (Printf.sprintf "unknown declaration #%i" d) p

(* Names are made legal by the HXIR side (`hxir lower --target haxe`, phase legalize-names,
   driven by the target description `haxe`). The loader only checks them: no encoding here,
   so the rules live in one place. "main" is reserved because the module class gets its own main. *)
let reserved = ["abstract";"break";"case";"cast";"catch";"class";"continue";"default";"do";"dynamic";
	"else";"enum";"extends";"extern";"false";"final";"for";"function";"if";"implements";"import";"in";
	"inline";"interface";"macro";"new";"null";"operator";"overload";"override";"package";"private";
	"public";"return";"static";"switch";"this";"throw";"true";"try";"typedef";"untyped";"using";"var";
	"while";"trace";"super";"main"]

let not_legal what s p =
	error (Printf.sprintf "%s name %S is not legal for target haxe; run `hxir lower --target haxe` first" what s) p

let ident_p what p s =
	let ok_char = function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false in
	if s = "" || (match s.[0] with '0'..'9' -> true | _ -> false)
		|| not (String.for_all ok_char s) || List.mem s reserved then not_legal what s p;
	s


let type_name_p p s =
	let s = ident_p "type/constructor" p s in
	(match s.[0] with 'A'..'Z' -> () | _ -> not_legal "type/constructor" s p);
	s


let make_type_params m path host names p =
	List.map (fun n ->
		let c = mk_class m (fst path @ [snd path],n) p p in
		mk_type_param c host None None
	) names

(* Types *)

let module_type_of ctx d p = match find_decl ctx d p with
	| DRecord (c,_) | DClass (c,_,_) | DNamespace c -> TClassDecl c
	| DEnum (en,_) -> TEnumDecl en
	| DExtern mt -> mt
	| _ -> error "not a type" p

let owner ctx d = try Hashtbl.find ctx.owner_of d with Not_found -> ctx.main_class

let extern_class ctx d p = match find_decl ctx d p with
	| DExtern (TClassDecl c) | DClass (c,_,_) | DRecord (c,_) -> c
	| _ -> error "a class was expected" p

(* haxe:read and haxe:write: how Haxe code may read and write a variable *)
let set_access cf a p =
	let get k = match field a k with
		| JNull -> AccNormal
		| j -> (match to_string j p with
			| "default" -> AccNormal | "null" -> AccNo | "never" -> AccNever | "ctor" -> AccCtor
			| "call" -> AccCall | "privateCall" -> AccPrivateCall | "inline" -> AccInline
			| s -> error ("unknown variable access " ^ s) p)
	in
	if field a "haxe:read" <> JNull || field a "haxe:write" <> JNull then
		cf.cf_kind <- Var { v_read = get "haxe:read"; v_write = get "haxe:write" }

let rec load_type ctx p j =
	let basic = ctx.tctx.com.basic in
	match j with
	| JString "int" -> basic.tint
	| JString "float" -> basic.tfloat
	| JString "bool" -> basic.tbool
	| JString "string" -> basic.tstring
	| JString "void" -> basic.tvoid
	| JString "dyn" -> t_dynamic
	(* dyn tier *)
	| JString "any" -> basic.tany
	| JObject ["null",t] -> basic.tnull (load_type ctx p t)
	| JObject ["anon",JArray fl] ->
		let fields = List.fold_left (fun acc f ->
			let cf = mk_field (to_string (field f "name") p) (load_type ctx p (field f "t")) p p in
			if field f "opt" = JBool true then cf.cf_meta <- [Meta.Optional,[],p];
			(* a method of a structure, or a variable with access other than plain *)
			if field (field f "attrs") "haxe:method" = JBool true then cf.cf_kind <- Method MethNormal
			else set_access cf (field f "attrs") p;
			PMap.add cf.cf_name cf acc
		) PMap.empty fl in
		mk_anon ~fields (ref Closed)
	| JString "char" -> basic.tint
	| JString "unit" -> TEnum (ctx.unit,[])
	| JObject ["array",t] -> basic.tarray (load_type ctx p t)
	| JObject ["fn",f] ->
		let opt = List.map (fun i -> to_int i p) (to_list (field f "opt")) in
		let args = List.mapi (fun i t -> "",List.mem i opt,load_type ctx p t) (to_list (field f "params")) in
		TFun (args,load_type ctx p (field f "ret"))
	| JObject ["inst",i] ->
		let params = List.map (load_type ctx p) (to_list (field i "args")) in
		(match find_decl ctx (to_int (field i "decl") p) p with
		| DRecord (c,_) | DClass (c,_,_) | DExtern (TClassDecl c) | DNamespace c -> TInst (c,params)
		| DEnum (e,_) | DExtern (TEnumDecl e) -> TEnum (e,params)
		| DExtern (TAbstractDecl a) -> TAbstract (a,params)
		| DExtern (TTypeDecl t) -> TType (t,params)
		| DFunc _ | DGlobal _ -> error "a function or global is not a type" p)
	| JObject ["statics",d] -> (Texpr.Builder.make_typeexpr (module_type_of ctx (to_int d p) p) p).etype
	| JObject ["param",i] ->
		let i = to_int i p in
		(try (List.nth ctx.params i).ttp_type with _ -> error (Printf.sprintf "type parameter T%i out of range" i) p)
	| _ -> error "bad type" p

let type_params_of t = match follow t with
	| TInst (_,pl) | TEnum (_,pl) -> pl
	| _ -> []

(* the type arguments of class c, seen from a value of type t (a subclass of c) *)
let params_as c t =
	let rec find c0 pl =
		if c0 == c then Some pl
		else
			let up (s,spl) = find s (List.map (apply_params c0.cl_params pl) spl) in
			let supers = (match c0.cl_super with Some x -> [x] | None -> []) @ c0.cl_implements in
			List.fold_left (fun acc x -> match acc with Some _ -> acc | None -> up x) None supers
	in
	match follow t with
	| TInst (c0,pl) -> (match find c0 pl with Some pl -> pl | None -> pl)
	| _ -> []

(* Typing unifies where a value flows into a place of another type. Besides checking, that tells
   DCE which fields of a class a structure uses: do it again for the values HXIR passes on *)
let flow e t = try Type.unify e.etype t with Unify_error _ -> ()

let call f args t p =
	(match follow f.etype with
	| TFun (ps,_) -> List.iteri (fun i a -> match List.nth_opt ps i with Some (_,_,pt) -> flow a pt | None -> ()) args
	| _ -> ());
	mk (TCall (f,args)) t p

let method_call recv c pl cf targs args t p =
	let ft = apply_params (c.cl_params @ cf.cf_params) (pl @ targs) cf.cf_type in
	call (mk (TField (recv,FInstance (c,pl,cf))) ft p) args t p

(* Expressions *)

let binop p = function
	| "add" -> OpAdd | "sub" -> OpSub | "mul" -> OpMult | "div" -> OpDiv | "mod" -> OpMod
	| "eq" -> OpEq | "ne" -> OpNotEq | "lt" -> OpLt | "le" -> OpLte | "gt" -> OpGt
	| "ge" -> OpGte | "and" -> OpBoolAnd | "or" -> OpBoolOr
	| "band" -> OpAnd | "bor" -> OpOr | "bxor" -> OpXor | "shl" -> OpShl | "shr" -> OpShr | "ushr" -> OpUShr
	| s -> error ("unknown operator " ^ s) p

let load_const ctx p j = match j with
	| JObject ["int",JString s] -> TInt (Int32.of_string s)
	| JObject ["float",JString s] -> TFloat s
	| JObject ["bool",JBool b] -> TBool b
	| JObject ["string",JString s] -> TString s
	| JObject ["char",c] -> TInt (Int32.of_int (to_int c p))
	| _ -> error "bad constant" p

let unit_value ctx p =
	let ef = PMap.find "U" ctx.unit.e_constrs in
	Type.mk (TField (Texpr.Builder.make_typeexpr (TEnumDecl ctx.unit) p,FEnum (ctx.unit,ef))) (TEnum (ctx.unit,[])) p

let const_type ctx = function
	| TInt _ -> ctx.tctx.com.basic.tint
	| TFloat _ -> ctx.tctx.com.basic.tfloat
	| TBool _ -> ctx.tctx.com.basic.tbool
	| TString _ -> ctx.tctx.com.basic.tstring
	| _ -> t_dynamic

let static_call ctx c cf tl args t p =
	let ef = Texpr.Builder.make_static_field c cf p in
	let ef = { ef with etype = apply_params cf.cf_params tl cf.cf_type } in
	call ef args t p

let rt_call ctx name args t p =
	let cf = try PMap.find name ctx.rt.cl_statics with Not_found -> error ("unknown intrinsic " ^ name) p in
	static_call ctx ctx.rt cf [] args t p

let declare_var ctx j p =
	let id = to_int (field j "id") p in
	let v = alloc_var (VUser TVOLocalVariable) (ident_p "variable" p (to_string (field j "name") p)) (load_type ctx p (field j "t")) p in
	if field j "mut" <> JBool true then add_var_flag v VFinal;
	Hashtbl.replace ctx.vars id v;
	v

(* an enum of the module, or one Haxe has, with its constructors by index *)
let enum_of ctx d p = match find_decl ctx d p with
	| DEnum (en,ctors) -> Some (en,ctors)
	| DExtern (TEnumDecl en) ->
		let ctors = Array.of_list (List.map (fun n -> PMap.find n en.e_constrs) en.e_names) in
		Array.sort (fun a b -> compare a.ef_index b.ef_index) ctors;
		Some (en,ctors)
	| _ -> None

let rec load_expr ctx j =
	let p = pos ctx (field j "p") in
	(* a node whose type arguments do not fit its declaration: say which node and where *)
	try load_expr' ctx j p with ApplyParamsMismatch ->
		error ("wrong number of type arguments in " ^ (match field j "k" with JString k -> k | _ -> "a node")) p

and load_expr' ctx j p =
	let t = load_type ctx p (field j "t") in
	let e x = load_expr ctx (field j x) in
	let el x = List.map (load_expr ctx) (to_list (field j x)) in
	let eo x = match field j x with JNull -> None | v -> Some (load_expr ctx v) in
	let tl x = List.map (load_type ctx p) (to_list (field j x)) in
	let num x = to_int (field j x) p in
	let mk e = mk e t p in
	match to_string (field j "k") p with
	| "const" ->
		(match field j "c" with
		| JObject ["unit",_] -> unit_value ctx p
		| c -> mk (TConst (load_const ctx p c)))
	| "local" when ctx.this_id = Some (to_int (field (field j "v") "id") p) -> Type.mk (TConst TThis) ctx.this_t p
	| "local" ->
		let id = to_int (field (field j "v") "id") p in
		(try mk (TLocal (Hashtbl.find ctx.vars id)) with Not_found -> error (Printf.sprintf "unbound variable #%i" id) p)
	| "binop" ->
		let a = e "a" and b = e "b" in
		let op = binop p (to_string (field j "op") p) in
		(* Haxe's Int / Int is a Float, HXIR's keeps the operand type *)
		if op = OpDiv && ExtType.is_int (follow t) then rt_call ctx "intDiv" [a;b] t p
		else mk (TBinop (op,a,b))
	| "unop" ->
		let op = (match to_string (field j "op") p with "neg" -> Neg | "bnot" -> NegBits | _ -> Not) in
		mk (TUnop (op,Prefix,e "a"))
	| "assign" ->
		let l = e "lhs" and r = e "rhs" in
		flow r l.etype;
		Type.mk (TBinop (OpAssign,l,r)) l.etype p
	| "assignOp" ->
		let l = e "lhs" and r = e "rhs" in
		let op = binop p (to_string (field j "op") p) in
		(* Int /= Int: as for TBinop, keep Int division (the left side is evaluated twice) *)
		if op = OpDiv && ExtType.is_int (follow l.etype) then
			Type.mk (TBinop (OpAssign,l,rt_call ctx "intDiv" [l;r] l.etype p)) l.etype p
		else Type.mk (TBinop (OpAssignOp op,l,r)) l.etype p
	(* expressions that do not complete are typed Dynamic in Haxe: they may stand for a value *)
	| "throw" -> Type.mk (TThrow (e "e")) t_dynamic p
	| "tryCatch" ->
		let body = e "body" in
		let catches = List.map (fun c ->
			let v = declare_var ctx (field c "v") p in
			v.v_kind <- VUser TVOCatchVariable;
			v,load_expr ctx (field c "body")
		) (to_list (field j "handlers")) in
		mk (TTry (body,catches))
	| "callDecl" ->
		(match find_decl ctx (num "decl") p with
		| DFunc cf -> static_call ctx (owner ctx (num "decl")) cf (tl "targs") (el "args") t p
		| _ -> error "call of a non-function" p)
	| "declRef" ->
		(match find_decl ctx (num "decl") p with
		| DFunc cf -> let c = owner ctx (num "decl") in Type.mk (TField (Texpr.Builder.make_static_this c p,FStatic (c,cf))) t p
		| _ -> error "reference to a non-function" p)
	| "call" -> call (e "f") (el "args") t p
	| "intrinsic" ->
		let args = el "args" in
		(match to_string (field j "name") p, args with
		| "arrayLength",[a] ->
			let cf = PMap.find "length" ctx.array_class.cl_fields in
			mk (TField (a,FInstance (ctx.array_class,type_params_of a.etype,cf)))
		| ("charToInt" | "intToChar"),[x] -> { x with etype = t }
		| "arrayPush",[a;x] ->
			let cf = PMap.find "push" ctx.array_class.cl_fields in
			let pl = type_params_of a.etype in
			let ef = Type.mk (TField (a,FInstance (ctx.array_class,pl,cf))) (apply_params ctx.array_class.cl_params pl cf.cf_type) p in
			Type.mk (TCall (ef,[x])) ctx.tctx.com.basic.tint p
		| "floatToString",[x] when ctx.host_floats -> rt_call ctx "hostFloatToString" [x] t p
		(* Std.string itself: DCE keeps the toString of the argument's class only there *)
		| "dynToString",[x] ->
			let m = ctx.tctx.g.do_load_module ctx.tctx ([],"Std") p in
			(match List.find_opt (fun mt -> (t_infos mt).mt_path = ([],"Std")) m.m_types with
			| Some (TClassDecl c) -> static_call ctx c (PMap.find "string" c.cl_statics) [] [x] t p
			| _ -> error "cannot find Std" p)
		| name,_ -> rt_call ctx name args t p)
	| "newRecord" ->
		(match find_decl ctx (num "decl") p with
		| DRecord (c,_) -> mk (TNew (c,tl "targs",el "args"))
		| _ -> error "new of a non-record" p)
	| "field" ->
		(match find_decl ctx (num "decl") p with
		| DRecord (c,fields) | DClass (c,fields,_) ->
			let x = e "e" in
			mk (TField (x,FInstance (c,type_params_of x.etype,fields.(num "index"))))
		| _ -> error "field of a non-record" p)
	(* obj tier *)
	| "new" ->
		(match find_decl ctx (num "decl") p with
		| DClass (c,_,_) | DExtern (TClassDecl c) -> mk (TNew (c,tl "targs",el "args"))
		| _ -> error "new of a non-class" p)
	| "virtCall" ->
		(match find_decl ctx (num "decl") p with
		| DClass (c,_,methods) ->
			let recv = e "recv" in
			(* cargs: the class arguments, given when the receiver is typed by a type parameter *)
			let pl = match field j "cargs" with JNull -> params_as c recv.etype | _ -> tl "cargs" in
			method_call recv c pl methods.(num "method") (tl "targs") (el "args") t p
		| _ -> error "virtCall on a non-class" p)
	| "directCall" ->
		(* Haxe calls an implementation without dispatch only as super.m(...) *)
		(match find_decl ctx (num "decl") p with
		| DClass (c,_,methods) ->
			let recv = e "recv" in
			(match recv.eexpr with TConst TThis -> () | _ -> error "directCall: Haxe needs the receiver to be this" p);
			let pl = params_as c recv.etype in
			method_call (Type.mk (TConst TSuper) (TInst (c,pl)) p) c pl methods.(num "method") (tl "targs") (el "args") t p
		| _ -> error "directCall on a non-class" p)
	| "ctorCall" ->
		(match find_decl ctx (num "decl") p with
		| DClass (c,_,_) | DExtern (TClassDecl c) ->
			let recv = e "recv" in
			(match recv.eexpr with TConst TThis -> () | _ -> error "ctorCall: Haxe needs the receiver to be this" p);
			mk (TCall (Type.mk (TConst TSuper) (TInst (c,tl "targs")) p,el "args"))
		| _ -> error "ctorCall on a non-class" p)
	| "global" ->
		(match find_decl ctx (num "decl") p with
		| DGlobal cf -> let c = owner ctx (num "decl") in mk (TField (Texpr.Builder.make_static_this c p,FStatic (c,cf)))
		| _ -> error "global of a non-global" p)
	(* dyn tier *)
	| "null" -> mk (TConst TNull)
	| "objectDecl" ->
		mk (TObjectDecl (List.map (fun f ->
			let n = to_string (field f "name") p in
			let ok = n <> "" && String.for_all (function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false) n in
			(n,p,if ok then NoQuotes else DoubleQuotes),load_expr ctx (field f "e")
		) (to_list (field j "fields"))))
	| "dynField" ->
		let x = e "e" in
		let n = to_string (field j "name") p in
		(match follow x.etype with
		| TAnon a when PMap.mem n a.a_fields -> mk (TField (x,FAnon (PMap.find n a.a_fields)))
		| _ -> mk (TField (x,FDynamic n)))
	(* host tier *)
	| "externCall" | "externField" as k ->
		let c = extern_class ctx (num "decl") p in
		let name = to_string (field j "name") p in
		let targs = tl "targs" in
		let fa,ft = if field j "static" = JBool true then begin
				let cf = try PMap.find name c.cl_statics with Not_found -> error ("unknown static field " ^ name) p in
				let te = Texpr.Builder.make_typeexpr (TClassDecl c) p in
				(te,FStatic (c,cf)),(fun () -> apply_params cf.cf_params targs cf.cf_type)
			end else begin
				let recv = e "recv" in
				let pl = params_as c recv.etype in
				let owner,t,cf = try raw_class_field (fun cf -> cf.cf_type) c pl name with Not_found -> error ("unknown field " ^ name) p in
				let oc,opl = match owner with Some x -> x | None -> c,pl in
				let recv = if field j "super" = JBool true then Type.mk (TConst TSuper) (TInst (oc,opl)) p else recv in
				let is_method = match cf.cf_kind with Method _ -> true | _ -> false in
				(recv,if k = "externField" && is_method then FClosure (Some (oc,opl),cf) else FInstance (oc,opl,cf)),(fun () -> apply_params cf.cf_params targs t)
			end
		in
		if k = "externField" then mk (TField (fst fa,snd fa))
		(* a field as a value already has its instantiated type: only a call needs the function's *)
		else
			let ft = match field j "ft" with JNull -> ft () | j -> load_type ctx p j in
			call (Type.mk (TField (fst fa,snd fa)) ft p) (el "args") t p
	| "typeRef" -> mk (TTypeExpr (module_type_of ctx (num "decl") p))
	| "foreign" ->
		(match field j "host",field j "ident" with
		| JString "haxe",JString s -> mk (TIdent s)
		| _ -> error "foreign: only host haxe identifiers are known" p)
	| "construct" ->
		(match enum_of ctx (num "decl") p with
		| Some (en,ctors) ->
			let ef = ctors.(num "ctor") in
			let args = el "args" in
			let et = Texpr.Builder.make_typeexpr (TEnumDecl en) p in
			let fa = TField (et,FEnum (en,ef)) in
			(* a constructor with only optional arguments can be called with none *)
			(match follow ef.ef_type with
			| TFun _ -> call (Type.mk fa (apply_params en.e_params (tl "targs") ef.ef_type) p) args t p
			| _ -> mk fa)
		| None -> error "constructor of a non-enum" p)
	| "enumIndex" -> mk (TEnumIndex (e "e"))
	| "enumParam" ->
		(match find_decl ctx (num "decl") p with
		| DEnum (_,ctors) -> mk (TEnumParameter (e "e",ctors.(num "ctor"),num "index"))
		| DExtern (TEnumDecl en) ->
			let i = num "ctor" in
			mk (TEnumParameter (e "e",PMap.foldi (fun _ ef acc -> if ef.ef_index = i then ef else acc) en.e_constrs (PMap.find (List.hd en.e_names) en.e_constrs),num "index"))
		| _ -> error "enum parameter of a non-enum" p)
	| "switch" ->
		let subject = e "subject" in
		let cases = List.map (fun c ->
			let pats = List.map (fun v -> let ct = load_const ctx p v in Type.mk (TConst ct) (const_type ctx ct) p) (to_list (field c "values")) in
			{ case_patterns = pats; case_expr = load_expr ctx (field c "body") }
		) (to_list (field j "cases")) in
		let default = eo "default" in
		mk (TSwitch { switch_subject = subject; switch_cases = cases; switch_default = default; switch_exhaustive = default = None })
	| "lambda" ->
		let args = List.map (fun v -> declare_param ctx v p) (to_list (field j "params")) in
		let ret = load_type ctx p (field j "ret") in
		mk (TFunction { tf_args = args; tf_type = ret; tf_expr = function_body ctx ret (e "body") })
	| "varDecl" ->
		let init = eo "init" in
		let v = declare_var ctx (field j "v") p in
		(* a forward-declared local function is initialised to null *)
		let init = match init,follow v.v_type with
			| None,TFun _ -> Some (Type.mk (TConst TNull) v.v_type p)
			| _ -> init
		in
		Option.may (fun x -> flow x v.v_type) init;
		mk (TVar (v,init))
	| "block" -> mk (TBlock (el "es"))
	| "ite" -> mk (TIf (e "cond",e "then",eo "else"))
	| "while" -> mk (TWhile (e "cond",e "body",NormalWhile))
	| "ret" -> Type.mk (TReturn (eo "e")) t_dynamic p
	| "brk" -> Type.mk TBreak t_dynamic p
	| "cont" -> Type.mk TContinue t_dynamic p
	| "arrayDecl" -> mk (TArrayDecl (el "es"))
	| "index" -> mk (TArray (e "a",e "i"))
	| "cast" ->
		let x = e "e" in
		(* typing unifies here; that also tells DCE which fields a structure uses *)
		(try Type.unify x.etype t with Unify_error _ -> ());
		mk (TCast (x,None))
	| "closure" -> error "closure is a low-tier node; Haxe reads high-tier HXIR (lambdas are compiled by Haxe itself)" p
	| k -> error ("unknown expression kind " ^ k) p

(* a parameter, with its default value when it is optional *)
and declare_param ctx v p =
	let tv = declare_var ctx v p in
	tv,(match field v "default",field v "opt" with
		| JNull,JBool true -> Some (Type.mk (TConst TNull) tv.v_type p)
		| JNull,_ -> None
		| j,_ -> Some (load_expr ctx j))

(* HXIR function bodies are expressions whose value is the result;
   typed AST bodies return explicitly. *)
and function_body ctx ret body =
	if ExtType.is_void (follow ret) then mk_block body
	else mk_block (return_tail ctx body)

(* push the return into the value position: { a; b } -> { a; return b },
   if c a else b -> if c return a else return b, and into a switch's cases; a tail that already returns or throws stays *)
and return_tail ctx e =
	let tvoid = ctx.tctx.com.basic.tvoid in
	match e.eexpr with
	| TReturn _ | TThrow _ -> e
	| TBlock (_ :: _ as el) ->
		let rec loop = function
			| [x] -> [return_tail ctx x]
			| x :: l -> x :: loop l
			| [] -> []
		in
		{ e with eexpr = TBlock (loop el); etype = tvoid }
	| TIf (c,a,Some b) -> { e with eexpr = TIf (c,return_tail ctx a,Some (return_tail ctx b)); etype = tvoid }
	| TSwitch sw ->
		let cases = List.map (fun c -> { c with case_expr = return_tail ctx c.case_expr }) sw.switch_cases in
		{ e with eexpr = TSwitch { sw with switch_cases = cases; switch_default = Option.map (return_tail ctx) sw.switch_default }; etype = tvoid }
	| _ -> Type.mk (TReturn (Some e)) t_dynamic e.epos

let find_class m path p =
	try
		List.find_map (function TClassDecl c when c.cl_path = path -> Some c | _ -> None) m.m_types |> Option.get
	with _ -> error ("cannot find class " ^ s_type_path path) p

(* Entry point *)

(* Frontends linked into the compiler (haxe_of_ocaml): the extension of their source files and the
   function that reads such a file into an HXIR module. A frontend hands the module over as a value;
   .hxir files are its JSON form. *)
type frontend = {
	ext : string;
	read : string -> Json.t;
}

(* The runtime, in Haxe (hxir.Rt, and the frontends' own): $HAXE_OF_OCAML_RUNTIME, or
   haxe_of_ocaml/runtime next to the binary. *)
let runtime () = match Sys.getenv_opt "HAXE_OF_OCAML_RUNTIME" with
	| Some dir -> dir
	| None -> List.fold_left Filename.concat (Filename.dirname Sys.executable_name) ["haxe_of_ocaml";"runtime"]

let frontends : frontend list ref = ref []

let frontend_of file = List.find_opt (fun f -> Filename.check_suffix file f.ext) !frontends

let rec load tctx file =
	let p0 = { pfile = file; pmin = 0; pmax = 0 } in
	let json = match frontend_of file with
		| Some f -> f.read file
		| None ->
			try HxirJson.parse (Std.input_file ~bin:true file) with
			| HxirJson.Parse_error (i,msg) -> error (Printf.sprintf "%s at byte %i" msg i) p0
			| Sys_error msg -> error msg p0
	in
	load_value tctx file json

and load_value tctx file json =
	let com = tctx.com in
	let p0 = { pfile = file; pmin = 0; pmax = 0 } in
	(* "chir": the key of the files chir-lab writes *)
	let version = to_string (match field json "hxir" with JNull -> field json "chir" | v -> v) p0 in
	if version <> "0.4" then error ("unsupported HXIR version " ^ version) p0;
	let mname = type_name_p p0 (to_string (field json "module") p0) in
	(* each HXIR module gets its own package, so its types cannot clash with the standard library *)
	let pack = [String.lowercase_ascii mname] in
	let path = (pack,mname) in
	let m = TypeloadModule.ModuleLevel.make_module com tctx.g path file p0 in
	let rt_module = tctx.g.do_load_module tctx (["hxir"],"Rt") p0 in
	let unit_module = tctx.g.do_load_module tctx (["hxir"],"Unit") p0 in
	Typecore.flush_pass tctx.g PBuildClass "hxir";
	let main_class = mk_class m path p0 p0 in
	let ctx = {
		tctx = tctx;
		file = file;
		files = Array.of_list (List.map (fun f -> to_string f p0) (to_list (field json "files")));
		decls = Hashtbl.create 0;
		vars = Hashtbl.create 0;
		main_class = main_class;
		rt = find_class rt_module (["hxir"],"Rt") p0;
		unit = (match unit_module.m_types with [TEnumDecl en] -> en | _ -> error "cannot find hxir.Unit" p0);
		array_class = (match com.basic.tarray t_dynamic with TInst (c,_) -> c | _ -> die "" __LOC__);
		params = [];
		host_floats = field (field json "profile") "floatToString" = JString "host";
		owner_of = Hashtbl.create 0;
		this_id = None;
		this_t = t_dynamic;
	} in
	let decls = to_list (field json "decls") in
	let types = ref [] in
	(* obj tier: functions that are methods or constructors of a class: id -> (class id, name, override) *)
	let owners = Hashtbl.create 0 in
	let nparams = Hashtbl.create 0 in
	List.iter (fun d ->
		if field d "kind" = JString "class" then begin
			let cid = to_int (field d "id") p0 in
			Hashtbl.replace nparams cid (List.length (to_list (field d "tparams")));
			List.iter (fun mj -> match field mj "decl" with
				| JNull -> ()
				| fid -> Hashtbl.replace owners (to_int fid p0) (cid,to_string (field mj "name") p0,field mj "override" = JBool true)
			) (to_list (field d "methods"));
			(match field d "ctor" with JNull -> () | fid -> Hashtbl.replace owners (to_int fid p0) (cid,"new",false))
		end
	) decls;
	let class_of id p = match find_decl ctx id p with DClass (c,_,_) -> c | _ -> error "not a class" p in
	(* haxe:* attributes: the original type paths and the classes that hold statics *)
	let attr d k = field (field d "attrs") k in
	let split p s = match List.rev (String.split_on_char '.' s) with
		| n :: pack -> List.rev pack,n
		| [] -> error "empty path" p
	in
	let known_paths = Hashtbl.create 0 in
	List.iter (fun d -> match attr d "haxe:path" with JString s -> Hashtbl.replace known_paths (split p0 s) () | _ -> ()) decls;
	let by_path = Hashtbl.create 0 in
	(* the types go back to the modules they came from: Haxe finds a type by its module *)
	let modules = Hashtbl.create 0 in
	let module_of d p = match attr d "haxe:module" with
		| JString s ->
			let mp = split p s in
			(try Hashtbl.find modules mp with Not_found ->
				let om = TypeloadModule.ModuleLevel.make_module com tctx.g mp file p0 in
				Hashtbl.add modules mp om;
				om)
		| _ -> m
	in
	let tpath_of d p name = match attr d "haxe:path" with
		| JString s -> split p s
		| _ -> (pack,type_name_p p name)
	in
	(* a static keeps its class and name when that class is part of the module *)
	let owner_path d p = match attr d "haxe:owner",attr d "haxe:name" with
		| JString o,JString n when Hashtbl.mem known_paths (split p o) -> Some (split p o,n)
		| _ -> None
	in
	(* 1. create the types, so that declarations can refer to each other *)
	let shells = List.map (fun d ->
		let p = pos ctx (field d "pos") in
		let name = to_string (field d "name") p in
		let tparams = List.map (fun n -> to_string n p) (to_list (field d "tparams")) in
		let id = to_int (field d "id") p in
		match to_string (field d "kind") p with
		| "namespace" ->
			let c = mk_class (module_of d p) (tpath_of d p name) p p in
			types := TClassDecl c :: !types;
			Hashtbl.replace by_path c.cl_path c;
			Hashtbl.replace ctx.decls id (DNamespace c);
			(d,p,id,`Namespace c)
		| "record" | "class" | "interface" as k ->
			let c = mk_class (module_of d p) (tpath_of d p name) p p in
			Hashtbl.replace by_path c.cl_path c;
			c.cl_params <- make_type_params m c.cl_path TPHType tparams p;
			if k = "interface" then add_class_flag c CInterface;
			types := TClassDecl c :: !types;
			Hashtbl.replace ctx.decls id (if k = "record" then DRecord (c,[||]) else DClass (c,[||],[||]));
			(d,p,id,if k = "record" then `Record c else `Class c)
		| "enum" ->
			let en = mk_enum (module_of d p) (tpath_of d p name) p p in
			en.e_params <- make_type_params m en.e_path TPHType tparams p;
			en.e_type <- TType (enum_module_type en,[]);
			types := TEnumDecl en :: !types;
			Hashtbl.replace ctx.decls id (DEnum (en,[||]));
			(d,p,id,`Enum en)
		| "extern" ->
			if field d "host" <> JString "haxe" then error "extern of another host" p;
			(d,p,id,`Extern)
		| "func" when Hashtbl.mem owners id ->
			let (cid,mname,over) = Hashtbl.find owners id in
			let n = Hashtbl.find nparams cid in
			let mname = if mname = "new" then mname else ident_p "method" p mname in
			let cf = mk_field mname t_dynamic p p in
			cf.cf_kind <- Method MethNormal;
			if over then add_class_field_flag cf CfOverride;
			(* the class's type parameters come first *)
			let own = List.filteri (fun i _ -> i >= n) tparams in
			cf.cf_params <- make_type_params m (fst path @ [snd path],name) TPHMethod own p;
			Hashtbl.replace ctx.decls id (DFunc cf);
			(d,p,id,`Method (cf,cid))
		| "func" ->
			(* the entry function may keep the name main: it becomes the module class's main itself *)
			let op = owner_path d p in
			let name = match op with
				| Some (_,n) -> n
				| None -> if name = "main" && field json "entry" = JInt id then name else ident_p "function" p name
			in
			let cf = mk_field name ~static:true t_dynamic p p in
			cf.cf_kind <- Method MethNormal;
			cf.cf_params <- make_type_params m (fst path @ [snd path],name) TPHMethod tparams p;
			Hashtbl.replace ctx.decls id (DFunc cf);
			(d,p,id,`Func (cf,Option.map fst op))
		| "global" ->
			let op = owner_path d p in
			let cf = mk_field (match op with Some (_,n) -> n | None -> ident_p "global" p name) ~static:true t_dynamic p p in
			let mut = field d "mut" = JBool true in
			cf.cf_kind <- Var { v_read = AccNormal; v_write = if mut then AccNormal else AccNever };
			set_access cf (field d "attrs") p;
			if not mut then add_class_field_flag cf CfFinal;
			Hashtbl.replace ctx.decls id (DGlobal cf);
			(d,p,id,`Global (cf,Option.map fst op))
		| k -> error ("unknown declaration kind " ^ k) p
	) decls in
	(* haxe:meta: metadata, its arguments as Haxe source *)
	let load_meta a p =
		List.map (fun j ->
			let args = List.map (fun s ->
				match ParserEntry.parse_expr_string (ParserConfig.default_config com.defines) (to_string s p) p Error.raise_typing_error false with
				| ParseSuccess (e,_) -> e
				| ParseError (_,(_,p),_) -> error "bad metadata argument" p
			) (to_list (field j "args")) in
			(Meta.from_string (to_string (field j "name") p),args,p)
		) (to_list (field a "haxe:meta"))
	in
	List.iter (fun (d,p,_,shell) ->
		let meta = load_meta (field d "attrs") p in
		if meta <> [] then match shell with
		| `Namespace c | `Record c | `Class c -> c.cl_meta <- meta
		| `Enum en -> en.e_meta <- meta
		| `Method (cf,_) | `Func (cf,_) ->
			cf.cf_meta <- meta;
			(* a @:generic function is a template: only its instances are generated *)
			if Meta.has Meta.Generic meta then add_class_field_flag cf CfGeneric
		| `Global (cf,_) -> cf.cf_meta <- meta
		| `Extern -> ()
	) shells;
	(* haxe:properties: properties without storage, whose accessors are methods *)
	let load_properties c p d =
		List.iter (fun j ->
			let static = field j "static" = JBool true in
			let cf = mk_field (ident_p "property" p (to_string (field j "name") p)) ~static (load_type ctx p (field j "t")) p p in
			set_access cf j p;
			cf.cf_meta <- load_meta j p;
			if static then begin
				c.cl_statics <- PMap.add cf.cf_name cf c.cl_statics;
				c.cl_ordered_statics <- c.cl_ordered_statics @ [cf]
			end else begin
				c.cl_fields <- PMap.add cf.cf_name cf c.cl_fields;
				c.cl_ordered_fields <- c.cl_ordered_fields @ [cf]
			end
		) (to_list (attr d "haxe:properties"))
	in
	let load_fields c p d =
		List.map (fun f ->
			let cf = mk_field (ident_p "field" p (to_string (field f "name") p)) (load_type ctx p (field f "t")) p p in
			if field f "mut" <> JBool true then add_class_field_flag cf CfFinal;
			set_access cf (field f "attrs") p;
			cf.cf_meta <- load_meta (field f "attrs") p;
			c.cl_fields <- PMap.add cf.cf_name cf c.cl_fields;
			cf
		) (to_list (field d "fields"))
	in
	(* the modules are known before any module is read from source for an extern
	   declaration: that source may import them *)
	let register_modules () =
		let types = List.rev (if main_class.cl_ordered_statics = [] then !types else TClassDecl main_class :: !types) in
		let register om =
			let old = om.m_types in
			om.m_types <- List.filter (fun mt -> (t_infos mt).mt_module == om) types;
			(* the second time, only the types added since *)
			if com.module_lut#mem om.m_path then
				List.iter (fun mt -> if not (List.memq mt old) then com.module_lut#add_module_type om mt) om.m_types
			else com.module_lut#add om.m_path om
		in
		register m;
		Hashtbl.iter (fun _ om -> register om) modules
	in
	register_modules ();
	List.iter (fun (d,p,id,shell) -> match shell with
		| `Extern ->
			let mpath = split p (to_string (field d "module") p) and tpath = split p (to_string (field d "path") p) in
			let em = tctx.g.do_load_module tctx mpath p in
			let mt = try List.find (fun mt -> (t_infos mt).mt_path = tpath) em.m_types with Not_found -> error ("cannot find " ^ s_type_path tpath) p in
			Hashtbl.replace ctx.decls id (DExtern mt)
		| _ -> ()
	) shells;
	let add_static id op cf =
		let c = match op with Some path -> Hashtbl.find by_path path | None -> main_class in
		Hashtbl.replace ctx.owner_of id c;
		c.cl_statics <- PMap.add cf.cf_name cf c.cl_statics;
		c.cl_ordered_statics <- c.cl_ordered_statics @ [cf]
	in
	(* an instance of a @:generic class is marked as one, so that typing reuses it *)
	List.iter (fun (d,p,_,shell) -> match shell,attr d "haxe:genericOf" with
		| (`Record c | `Class c | `Namespace c),(JObject _ as g) ->
			ctx.params <- [];
			(match load_type ctx p (JObject ["inst",g]) with
			| TInst (base,tl) -> c.cl_kind <- KGenericInstance (base,tl)
			| _ -> ())
		| _ -> ()
	) shells;
	List.iter (fun (d,_,_,shell) -> match shell,attr d "haxe:moduleFields" with
		| (`Record c | `Class c | `Namespace c),JBool true ->
			c.cl_module.m_statics <- Some c;
			c.cl_kind <- KModuleFields c.cl_module;
			add_class_flag c CFinal
		| _ -> ()
	) shells;
	(* 2. signatures: record fields, enum constructors, function types *)
	List.iter (fun (d,p,id,shell) -> match shell with
		| `Namespace c ->
			ctx.params <- [];
			load_properties c p d
		| `Record c ->
			ctx.params <- c.cl_params;
			let fields = load_fields c p d in
			c.cl_ordered_fields <- fields;
			let this = Type.mk (TConst TThis) (TInst (c,extract_param_types c.cl_params)) p in
			let args = List.map (fun cf -> alloc_var (VUser TVOArgument) cf.cf_name cf.cf_type p) fields in
			let assigns = List.map2 (fun cf v ->
				let lhs = Type.mk (TField (this,FInstance (c,extract_param_types c.cl_params,cf))) cf.cf_type p in
				Type.mk (TBinop (OpAssign,lhs,Texpr.Builder.make_local v p)) cf.cf_type p
			) fields args in
			let tvoid = com.basic.tvoid in
			let ctor_t = TFun (List.map (fun v -> v.v_name,false,v.v_type) args,tvoid) in
			let ctor = mk_field "new" ctor_t p p in
			ctor.cf_kind <- Method MethNormal;
			ctor.cf_expr <- Some (Type.mk (TFunction {
				tf_args = List.map (fun v -> v,None) args;
				tf_type = tvoid;
				tf_expr = Type.mk (TBlock assigns) tvoid p;
			}) ctor_t p);
			c.cl_constructor <- Some ctor;
			Hashtbl.replace ctx.decls id (DRecord (c,Array.of_list fields))
		| `Class c ->
			ctx.params <- c.cl_params;
			let tref j = match load_type ctx p (JObject ["inst",j]) with
				| TInst (s,pl) -> s,pl
				| _ -> error "a class or interface was expected" p
			in
			let iface = has_class_flag c CInterface in
			if iface then c.cl_implements <- List.map tref (to_list (field d "extends"))
			else begin
				(match field d "super" with JNull -> () | j -> c.cl_super <- Some (tref j));
				c.cl_implements <- List.map tref (to_list (field d "interfaces"))
			end;
			let fields = if iface then [] else load_fields c p d in
			let methods = List.map (fun mj ->
				let cf = match field mj "decl" with
					| JNull ->
						(* an interface method, or an abstract one *)
						let cf = mk_field (ident_p "method" p (to_string (field mj "name") p)) (load_type ctx p (field mj "t")) p p in
						cf.cf_kind <- Method MethNormal;
						cf.cf_meta <- load_meta (field mj "attrs") p;
						if not iface then begin add_class_field_flag cf CfAbstract; add_class_flag c CAbstract end;
						cf
					| fid -> (match find_decl ctx (to_int fid p) p with DFunc cf -> cf | _ -> error "a method must be a function" p)
				in
				c.cl_fields <- PMap.add cf.cf_name cf c.cl_fields;
				cf
			) (to_list (field d "methods")) in
			c.cl_ordered_fields <- fields @ methods;
			load_properties c p d;
			(match field d "ctor" with
			| JNull -> ()
			| fid -> (match find_decl ctx (to_int fid p) p with DFunc cf -> c.cl_constructor <- Some cf | _ -> error "a constructor must be a function" p));
			Hashtbl.replace ctx.decls id (DClass (c,Array.of_list fields,Array.of_list methods))
		| `Enum en ->
			ctx.params <- en.e_params;
			let et = TEnum (en,extract_param_types en.e_params) in
			let ctors = List.mapi (fun i cj ->
				let name = ident_p "constructor" p (to_string (field cj "name") p) in
				let a = field cj "attrs" in
				let names = List.map (fun n -> to_string n p) (to_list (field a "haxe:argNames")) in
				let opt = List.map (fun i -> to_int i p) (to_list (field a "haxe:opt")) in
				let args = List.mapi (fun i t ->
					(match List.nth_opt names i with Some n -> n | None -> "a" ^ string_of_int i),List.mem i opt,load_type ctx p t
				) (to_list (field cj "args")) in
				let ef = {
					ef_name = name;
					ef_type = (if args = [] then et else TFun (args,et));
					ef_pos = p;
					ef_name_pos = p;
					ef_doc = None;
					ef_index = i;
					ef_params = [];
					ef_meta = load_meta a p;
				} in
				en.e_constrs <- PMap.add name ef en.e_constrs;
				ef
			) (to_list (field d "ctors")) in
			en.e_names <- List.map (fun ef -> ef.ef_name) ctors;
			Hashtbl.replace ctx.decls id (DEnum (en,Array.of_list ctors))
		| `Func (cf,op) ->
			ctx.params <- cf.cf_params;
			let args = List.map (fun v -> ident_p "parameter" p (to_string (field v "name") p),field v "opt" = JBool true,load_type ctx p (field v "t")) (to_list (field d "params")) in
			cf.cf_type <- TFun (args,load_type ctx p (field d "ret"));
			(* haxe:init: the body is the class's __init__, not a static *)
			if attr d "haxe:init" = JNull then add_static id op cf
		| `Method (cf,cid) ->
			let c = class_of cid p in
			ctx.params <- c.cl_params @ cf.cf_params;
			let args = match to_list (field d "params") with
				| _this :: l -> List.map (fun v -> ident_p "parameter" p (to_string (field v "name") p),field v "opt" = JBool true,load_type ctx p (field v "t")) l
				| [] -> error "a method needs this as its first parameter" p
			in
			cf.cf_type <- TFun (args,load_type ctx p (field d "ret"))
		| `Extern -> ()
		| `Global (cf,op) ->
			ctx.params <- [];
			cf.cf_type <- load_type ctx p (field d "t");
			add_static id op cf
	) shells;
	(* host tier: the classes of the modules loaded for extern declarations must be built
	   before their fields are looked up; they may extend the classes of this module, which
	   are complete by now (a build macro looks at the superclass's fields) *)
	Typecore.flush_pass tctx.g PBuildClass "hxir";
	(* 3. function bodies and initial values *)
	let func_expr cf p params body =
		let ret = (match cf.cf_type with TFun (_,r) -> r | _ -> die "" __LOC__) in
		cf.cf_expr <- Some (Type.mk (TFunction { tf_args = params; tf_type = ret; tf_expr = function_body ctx ret body }) cf.cf_type p)
	in
	List.iter (fun (d,p,_,shell) -> match shell with
		| `Func (cf,_) ->
			ctx.params <- cf.cf_params;
			Hashtbl.reset ctx.vars;
			let args = List.map (fun v -> declare_param ctx v p) (to_list (field d "params")) in
			func_expr cf p args (load_expr ctx (field d "body"))
		| `Method (cf,cid) ->
			let c = class_of cid p in
			ctx.params <- c.cl_params @ cf.cf_params;
			Hashtbl.reset ctx.vars;
			(match to_list (field d "params") with
			| this :: l ->
				ctx.this_id <- Some (to_int (field this "id") p);
				ctx.this_t <- TInst (c,extract_param_types c.cl_params);
				let args = List.map (fun v -> declare_param ctx v p) l in
				func_expr cf p args (load_expr ctx (field d "body"));
				ctx.this_id <- None
			| [] -> ())
		| `Global (cf,_) ->
			ctx.params <- [];
			Hashtbl.reset ctx.vars;
			(match field d "init" with JNull -> () | j -> cf.cf_expr <- Some (load_expr ctx j))
		| `Class c ->
			ctx.params <- c.cl_params;
			List.iter (fun fj ->
				Hashtbl.reset ctx.vars;
				match field fj "init" with
				| JNull -> ()
				| j -> (PMap.find (to_string (field fj "name") p) c.cl_fields).cf_expr <- Some (load_expr ctx j)
			) (to_list (field d "fields"))
		| _ -> ()
	) shells;
	List.iter (fun (d,p,_,shell) -> match shell,attr d "haxe:init" with
		| `Func ({ cf_expr = Some { eexpr = TFunction tf } },_),JString path ->
			let c = try Hashtbl.find by_path (split p path) with Not_found -> error ("unknown class " ^ path) p in
			TClass.modify_cl_init c tf.tf_expr false
		| _ -> ()
	) shells;
	(* 4. the entry function becomes the module class's main *)
	(match field json "entry" with
	| JNull -> ()
	| j ->
		let id = to_int j p0 in
		(match find_decl ctx id p0 with
		| DFunc cf when cf.cf_name = "main" ->
			(* a module-level main is found through its module *)
			let c = owner ctx id in
			if com.main.main_path = None then com.main.main_path <- Some (if is_module_fields_class c then c.cl_module.m_path else c.cl_path)
		| DFunc cf ->
			if com.main.main_path = None then com.main.main_path <- Some path;
			let tvoid = com.basic.tvoid in
			let main = mk_field "main" ~static:true (TFun ([],tvoid)) cf.cf_pos cf.cf_pos in
			main.cf_kind <- Method MethNormal;
			main.cf_expr <- Some (Type.mk (TFunction { tf_args = []; tf_type = tvoid; tf_expr = mk_block (static_call ctx (owner ctx id) cf [] [] tvoid cf.cf_pos) }) main.cf_type cf.cf_pos);
			main_class.cl_statics <- PMap.add "main" main main_class.cl_statics;
			main_class.cl_ordered_statics <- main_class.cl_ordered_statics @ [main]
		| _ -> error "entry is not a function" p0));
	List.iter (function TClassDecl c -> c.cl_type <- TType (class_module_type c,[]) | _ -> ()) !types;
	main_class.cl_type <- TType (class_module_type main_class,[]);
	register_modules ();
	m
