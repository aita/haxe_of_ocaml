(* Fir to HXIR, in continuation-passing style where it is needed.

   An expression without calls (no Apply, and no Exit to a Catch that is not itself without calls)
   is "direct": it becomes an HXIR expression, as it would be written by hand. Anything else is
   compiled to statements that end by returning: a call returns what the callee returns, and a
   function's result goes to its continuation. What they return is the next step of the program
   (a function of no arguments) or null at the end; the trampoline (firrt.Fir.run) takes the steps
   one after the other. firrt.Fir.app* and firrt.Fir.ret count how deep the target's stack is, and
   past a limit return a step instead of going on: the stack goes back to the trampoline, and
   recursion is as deep as the heap allows.

   A try pushes its handler on the runtime's handler stack, and its continuation pops it: an
   exception goes up the target's stack to the trampoline, which gives it to the handler on top.

   All values are dyn. Operations are static functions of firrt.Fir (mostly inline), named as the
   operations of Fir.Op; a language's own operations are its runtime's (Fir.Ext). *)

open Fir
module C = Hxirkit.Hxir

(* A variable of the generated code. The program's top level (outside functions and loops) runs
   once, so its variables are globals, and its continuations static functions: they would nest
   one in another, as deep as the program is long, and Python's parser refuses that. *)
type slot = L of C.var | G of int * C.ty
	| E of C.var * int * C.ty (* in a frame: the array of a function's variables, an index *)

type k = KVar of slot | KMeta of (C.node -> C.node)

type ctx = {
	m : C.m;
	fir : int;
	externs : (string,int) Hashtbl.t;
	vars : (int,slot) Hashtbl.t;
	globals : (string,int) Hashtbl.t;
	exits : (int,slot * int) Hashtbl.t; (* a Catch: its handler, and the depth of CPS trys around it *)
	mutable trys : int;
	mutable top : bool; (* at the top level *)
	mutable nest : int; (* how deeply the operation being compiled is in others *)
	mutable frame : (C.var * int ref) option; (* in a function compiled with a frame: it, its size *)
	oint : Json.t; (* the type of ints: firrt.OInt, 64 bits on some targets *)
}

let dyn = C.t_dyn

(* the type of an operation's result *)
let int_ops = ["neg";"add";"sub";"mul";"divu";"modu";"land";"lor";"lxor";"lsl";"lsr";"asr";
	"eq";"ne";"lt";"gt";"le";"ge";"compareInt";"isout";"not";"isint";"offsetint";
	"feq";"fne";"flt";"fgt";"fle";"fge";"fnlt";"fngt";"fnle";"fnge";"intoffloat";"compareFloat";
	"arraylength";"strlength";"strget";"byteslength";"bytesget";"tag"]
let float_ops = ["fneg";"fabs";"fadd";"fsub";"fmul";"fdiv";"floatofint"]
let void_ops = ["setfield";"setfieldc";"arrayset";"bytesset";"offsetref"]
let comparisons = ["eq";"ne";"lt";"gt";"le";"ge";"not";"isint";"isout";
	"feq";"fne";"flt";"fgt";"fle";"fge";"fnlt";"fngt";"fnle";"fnge"]

let op_type ctx name =
	if List.mem name int_ops then ctx.oint
	else if List.mem name float_ops then C.t_float
	else if List.mem name void_ops then C.t_void
	else if name = "bytesToString" then C.t_string
	else if String.ends_with ~suffix:"B" name then C.t_bool
	else dyn

let fir_call ctx t name args = C.static_call ctx.m t ctx.fir name args

let extern ctx path = match Hashtbl.find_opt ctx.externs path with
	| Some d -> d
	| None -> let d = C.extern_class ctx.m path in Hashtbl.replace ctx.externs path d; d

(* an int constant *)
let int ctx i = C.cast ctx.m ctx.oint (C.c_int i)
let unit_node ctx = int ctx 0

(* how deeply continuations may nest in a function before it gets a frame *)
let frame_depth = 12

(* a value as dyn: booleans become 0 or 1 *)
let as_dyn ctx n =
	let t = C.ty n in
	if t = dyn then n
	else if t = C.t_bool then fir_call ctx ctx.oint "b2i" [n]
	else if t = C.t_void then C.block ~t:ctx.oint [n; unit_node ctx]
	else n

(* strings are bytes: one character per byte *)
let latin1 s =
	let b = Buffer.create (String.length s) in
	String.iter (fun c -> Buffer.add_utf_8_uchar b (Uchar.of_int (Char.code c))) s;
	Buffer.contents b

(* the subject of a switch on strings: its cases are literals, UTF-8 on Neko (Fir.str) *)
let switch_subject ctx cases s =
	if List.exists (fun (str,_) -> String.exists (fun c -> Char.code c >= 128) str) cases then fir_call ctx C.t_string "utf8" [s]
	else s

(* a block nested more deeply (a long constant list) is a global of its own, initialized before:
   targets bound how deeply an expression nests (Python's parser) *)
let rec const ?(depth=0) ctx = function
	| CInt i -> int ctx i
	| CFloat s when Float.sign_bit (float_of_string s) && float_of_string s = 0. ->
		(* -0.0: not a constant, which the JVM generator writes as 0.0 (dconst_0) *)
		fir_call ctx C.t_float "negZero" []
	| CFloat s -> C.c_float s
	| CString s ->
		(* a string with characters past ASCII, or NULs: Fir.str makes it one byte a character
		   where strings are bytes (Neko), and puts back its NULs, written U+0100 (HashLink reads a
		   literal up to its first NUL) *)
		if String.exists (fun c -> c = '\000' || Char.code c >= 128) s then
			let b = Buffer.create (String.length s) in
			String.iter (fun c -> Buffer.add_utf_8_uchar b (Uchar.of_int (if c = '\000' then 0x100 else Char.code c))) s;
			fir_call ctx C.t_string "str" [C.c_string (Buffer.contents b)]
		else C.c_string s
	| CBlock _ as c when depth >= 24 ->
		let n = const ctx c in
		C.global_ref dyn (C.global ctx.m ~mut:false "const" dyn (Some n))
	| CBlock (tag,l) -> C.array_decl dyn (C.c_int tag :: List.map (fun c -> as_dyn ctx (const ~depth:(depth + 1) ctx c)) l)

let var ctx v = match Hashtbl.find_opt ctx.vars v.id with
	| Some cv -> cv
	| None -> failwith (Printf.sprintf "Fir: unbound %s/%d" v.name v.id)

let get = function
	| L v -> C.local v
	| G (d,t) -> C.global_ref t d
	| E (f,i,t) -> C.index t (C.local f) (C.c_int i)
let set s x = C.assign (get s) x
let decl s x = match s with L v -> C.var_decl v (Some x) | G _ | E _ -> set s x

let slot ctx name t =
	if ctx.top then G (C.global ctx.m ~mut:true name t None,t)
	else match ctx.frame with
	| Some (f,n) -> incr n; E (f,!n - 1,t)
	| None -> L (C.new_var ctx.m name t)

let declare ctx v =
	let s = slot ctx v.name dyn in
	Hashtbl.replace ctx.vars v.id s;
	s

(* a function value; at the top level a static function; in a frame, a static function of the
   frame and the parameters, and a function that calls it with the frame *)
let lam ctx ps body =
	let ps,prologue = List.split (List.map (function
		| L v -> v,[]
		| G (_,t) | E (_,_,t) as s -> let v = C.new_var ctx.m "p" t in v,[set s (C.local v)]) ps) in
	let body = C.block (List.concat prologue @ [body]) in
	let static ps = C.decl_ref (C.t_fn (List.map (fun (v : C.var) -> v.vt) ps) dyn) (C.func ctx.m "k" ps dyn body) in
	if ctx.top then static ps
	else match ctx.frame with
	| Some (f,_) ->
		let fn = static (f :: ps) in
		let ps' = List.map (fun (v : C.var) -> C.new_var ctx.m "p" v.vt) ps in
		C.lambda ps' dyn (C.ret (Some (C.call dyn fn (C.local f :: List.map C.local ps'))))
	| None -> C.lambda ps dyn body

(* compiles with [ctx.top] set to [b] *)
let at ctx b f =
	let saved = ctx.top in
	ctx.top <- b;
	Fun.protect ~finally:(fun () -> ctx.top <- saved) f

let global ctx name = match Hashtbl.find_opt ctx.globals name with
	| Some d -> d
	| None -> let d = C.global ctx.m ~mut:true name dyn None in Hashtbl.replace ctx.globals name d; d

(* without calls: [env] holds the Catches compiled as direct *)
let rec direct env = function
	| Var _ | Const _ | Fn _ -> true
	| Let (_,a,b) -> direct env a && direct env b
	| Letrec (_,b) -> direct env b
	| Apply _ -> false
	| Prim (_,args) -> List.for_all (direct env) args
	| If (a,b,c) -> direct env a && direct env b && direct env c
	| Switch (e,sw) ->
		direct env e && List.for_all (fun (_,x) -> direct env x) sw.consts
		&& List.for_all (fun (_,x) -> direct env x) sw.blocks && Option.fold ~none:true ~some:(direct env) sw.fail
	| StringSwitch (e,cases,fail) ->
		direct env e && List.for_all (fun (_,x) -> direct env x) cases && Option.fold ~none:true ~some:(direct env) fail
	| Catch (body,i,_,h) -> direct env h && direct (i :: env) body
	| Exit (i,args) -> List.mem i env && List.for_all (direct env) args
	(* an Exit may not leave a direct try: its handler would run inside it *)
	| Try (a,_,b) -> direct [] a && direct env b
	| Seq (a,b) | While (a,b) -> direct env a && direct env b
	| For (_,a,b,_,c) -> direct env a && direct env b && direct env c
	| Assign (_,e) -> direct env e

let trivial = function
	| Json.JObject (("k",Json.JString ("local" | "const")) :: _) -> true
	| _ -> false

(* a closure: Fir.clo(arity, function(params..., k) { ... }) *)
let rec closure ctx f = at ctx false (fun () ->
	let saved = ctx.trys and saved_frame = ctx.frame in
	ctx.trys <- 0;
	let code =
		if kdepth f.body <= frame_depth then begin
			ctx.frame <- None;
			let ps = List.map (declare ctx) f.params in
			let k = C.new_var ctx.m "k" dyn in
			let body = cps ctx f.body (KVar (L k)) in
			lam ctx (ps @ [L k]) body
		end else begin
			(* continuations nested so deep that Python's parser would refuse them: the function's
			   variables go to an array, its frame, and its continuations are static functions of it.
			   The variables it captures are copied in (captured, a variable does not change) *)
			let f_var = C.new_var ctx.m "frame" (C.t_array dyn) in
			let outer = List.filter_map (fun id -> match Hashtbl.find_opt ctx.vars id with
				| Some (L _ | E _ as s) -> Some (id,s)
				| _ -> None) (free_vars f) in
			ctx.frame <- Some (f_var,ref 0);
			let copies = List.map (fun (id,s) -> let s' = slot ctx "c" dyn in Hashtbl.replace ctx.vars id s'; s',s) outer in
			let ps = List.map (fun (v : var) -> C.new_var ctx.m v.name dyn) f.params and k = C.new_var ctx.m "k" dyn in
			let ps' = List.map (declare ctx) f.params and k' = slot ctx "k" dyn in
			let body = cps ctx f.body (KVar k') in
			let prologue = C.var_decl f_var (Some (C.array_decl dyn []))
				:: List.map (fun (s',s) -> set s' (get s)) copies
				@ List.map2 (fun s' p -> set s' (C.local p)) (ps' @ [k']) (ps @ [k]) in
			List.iter (fun (id,s) -> Hashtbl.replace ctx.vars id s) outer;
			C.lambda (ps @ [k]) dyn (C.block (prologue @ [body]))
		end in
	ctx.trys <- saved;
	ctx.frame <- saved_frame;
	fir_call ctx dyn "clo" [C.c_int (List.length f.params); code])

and letrec_decls ctx binds =
	let cvs = List.map (fun (v,_) -> declare ctx v) binds in
	List.map (fun cv -> decl cv (C.null ctx.m dyn)) cvs
	@ List.map2 (fun cv (_,f) -> set cv (closure ctx f)) cvs binds

(* how deeply the continuations of a function body nest, about *)
and kdepth e =
	let rec go e = if direct [] e then 0 else match e with
		| Let (_,a,b) | Seq (a,b) -> max (go a) (step a + go b)
		| Apply (f,args) -> List.fold_left (fun acc a -> acc + step a + go a) 0 (f :: args)
		| Prim (_,args) | Exit (_,args) -> List.fold_left (fun acc a -> acc + step a + go a) 0 args
		| If (a,b,c) -> step a + go a + max (go b) (go c)
		| Switch (a,sw) -> step a + go a + List.fold_left (fun acc (_,x) -> max acc (go x)) 0 (sw.consts @ sw.blocks)
			+ Option.fold ~none:0 ~some:go sw.fail
		| StringSwitch (a,cases,fail) -> step a + go a + List.fold_left (fun acc (_,x) -> max acc (go x)) 0 cases
			+ Option.fold ~none:0 ~some:go fail
		| Catch (a,_,_,b) | Try (a,_,b) | While (a,b) -> 1 + max (go a) (go b)
		| For (_,a,b,_,c) -> 2 + go a + go b + go c
		| Letrec (_,b) -> go b
		| Assign (_,a) -> go a
		| Var _ | Const _ | Fn _ -> 0
	and step e = if direct [] e then 0 else 1 in
	go e

(* the variables a function uses that it does not bind *)
and free_vars (f : fn) =
	let bound = Hashtbl.create 16 and free = Hashtbl.create 16 in
	let rec go e = match e with
		| Var v -> if not (Hashtbl.mem bound v.id) then Hashtbl.replace free v.id ()
		| Assign (v,a) -> go (Var v); go a
		| Const _ -> ()
		| Let (v,a,b) -> go a; Hashtbl.replace bound v.id (); go b
		| Letrec (binds,b) -> List.iter (fun (v,_) -> Hashtbl.replace bound v.id ()) binds; List.iter (fun (_,f) -> fn f) binds; go b
		| Fn f -> fn f
		| Apply (a,l) -> go a; List.iter go l
		| Prim (_,l) | Exit (_,l) -> List.iter go l
		| If (a,b,c) -> go a; go b; go c
		| Switch (a,sw) -> go a; List.iter (fun (_,x) -> go x) (sw.consts @ sw.blocks); Option.iter go sw.fail
		| StringSwitch (a,cases,fail) -> go a; List.iter (fun (_,x) -> go x) cases; Option.iter go fail
		| Catch (a,_,vs,b) -> go a; List.iter (fun (v : var) -> Hashtbl.replace bound v.id ()) vs; go b
		| Try (a,v,b) -> go a; Hashtbl.replace bound v.id (); go b
		| Seq (a,b) | While (a,b) -> go a; go b
		| For (v,a,b,_,c) -> go a; go b; Hashtbl.replace bound v.id (); go c
	and fn f = List.iter (fun (v : var) -> Hashtbl.replace bound v.id ()) f.params; go f.body in
	fn f;
	Hashtbl.fold (fun id () acc -> id :: acc) free []

(* a condition: an HXIR bool *)
and cond ctx env e = match e with
	| Prim (Op name,args) when List.mem name comparisons -> fir_call ctx C.t_bool (name ^ "B") (List.map (fun a -> as_dyn ctx (expr ctx env a)) args)
	| _ -> truthy ctx (expr ctx env e)

and truthy ctx n = if C.ty n = C.t_bool then n else fir_call ctx C.t_bool "isTrue" [n]

and prim ctx p (args : C.node list) = match p,args with
	| Op "raise",[x] -> C.node "throw" dyn ["e",x]
	| Op "ignore",[x] -> C.block ~t:ctx.oint [x; unit_node ctx]
	| Op "identity",[x] -> x
	| OpN ("makeblock",tag),_ -> C.array_decl dyn (C.c_int tag :: args)
	| OpN (name,n),_ -> fir_call ctx (op_type ctx name) name (args @ [C.c_int n])
	| Op name,_ -> fir_call ctx (op_type ctx name) name args
	| Ext (cls,name),_ ->
		(* an int goes as dyn: the runtime's function may take a Haxe Int, and the JVM generator does
		   not convert a 64-bit one *)
		let args = List.map (fun a -> if C.ty a = ctx.oint then C.cast ctx.m dyn a else a) args in
		C.static_call ctx.m dyn (extern ctx cls) name args
	| Global g,[] -> C.global_ref dyn (global ctx g)
	| SetGlobal g,[x] -> C.assign (C.global_ref dyn (global ctx g)) x
	| _ -> failwith "Fir: bad primitive"

and unify_ty a b = if a = b then a else dyn

(* a direct expression: its variables are local, as it makes no continuation; but those of the
   top level's lets are globals still (a module's definitions: Lua takes 200 locals a function) *)
and expr ctx env e = if not ctx.top then expr_ ctx env e else match e with
	| Let (v,a,b) ->
		let a = as_dyn ctx (expr ctx env a) in
		let cv = declare ctx v in
		let b = expr ctx env b in
		C.block ~t:(C.ty b) [decl cv a; b]
	| Letrec (binds,b) ->
		let decls = letrec_decls ctx binds in
		let b = expr ctx env b in
		C.block ~t:(C.ty b) (decls @ [b])
	| Seq (a,b) ->
		let a = expr ctx env a in
		let b = expr ctx env b in
		C.block ~t:(C.ty b) [a; b]
	| Prim (SetGlobal g,[x]) -> C.assign (C.global_ref dyn (global ctx g)) (as_dyn ctx (expr ctx env x))
	| _ -> at ctx false (fun () -> expr_ ctx env e)

and expr_ ctx env e : C.node =
	let ex = expr ctx env in
	let d x = as_dyn ctx (ex x) in
	match e with
	| Var v -> get (var ctx v)
	| Const c -> const ctx c
	| Fn f -> closure ctx f
	| Let (v,a,b) ->
		let a = d a in
		let cv = declare ctx v in
		let b = ex b in
		C.block ~t:(C.ty b) [decl cv a; b]
	| Letrec (binds,b) ->
		let decls = letrec_decls ctx binds in
		let b = ex b in
		C.block ~t:(C.ty b) (decls @ [b])
	| Prim (p,args) ->
		ctx.nest <- ctx.nest + 1;
		let args = List.map d args in
		ctx.nest <- ctx.nest - 1;
		let n = prim ctx p args in
		(* every so deep, the operation goes to a temporary: targets bound how deeply an expression
		   nests (Python's parser), as in a long list built element by element *)
		if ctx.nest > 0 && ctx.nest mod 24 = 0 then
			let decl,x = tmp ctx n in C.block ~t:(C.ty n) [decl; x]
		else n
	| If (c,a,b) ->
		let c = cond ctx env c in
		let a = ex a and b = ex b in
		let t = unify_ty (C.ty a) (C.ty b) in
		let fit n = if C.ty n = t then n else C.cast ctx.m dyn (as_dyn ctx n) in
		C.ite ~t c (fit a) (Some (fit b))
	| Switch (s,sw) ->
		let decl,x = tmp ctx (d s) in
		C.block ~t:dyn [decl; switch ctx x sw (fun e -> d e)]
	| StringSwitch (s,cases,fail) ->
		let s = switch_subject ctx cases (d s) in
		C.node "switch" dyn ["subject",s;
			"cases",Json.JArray (List.map (fun (str,b) -> Json.JObject ["values",Json.JArray [Json.JObject ["string",Json.JString (latin1 str)]]; "body",d b]) cases);
			"default",(match fail with Some f -> d f | None -> Json.JNull)]
	| Catch (body,i,ps,h) ->
		let pvs = List.map (declare ctx) ps in
		let h = d h in
		let j = C.new_var ctx.m ("exit" ^ string_of_int i) dyn in
		Hashtbl.replace ctx.exits i (L j,0);
		let body = expr ctx (i :: env) body in
		C.block ~t:dyn [C.var_decl j (Some (lam ctx pvs h)); as_dyn ctx body]
	| Exit (i,args) ->
		let j,_ = Hashtbl.find ctx.exits i in
		C.call dyn (get j) (List.map d args)
	| Try (a,v,h) ->
		let a = as_dyn ctx (expr ctx [] a) in
		let cv = C.new_var ctx.m v.name dyn in
		Hashtbl.replace ctx.vars v.id (L cv);
		C.try_catch ~t:dyn a [cv,d h]
	| Seq (a,b) ->
		let a = ex a in
		let b = ex b in
		C.block ~t:(C.ty b) [a; b]
	| While (c,b) ->
		let c = cond ctx env c in
		C.block ~t:ctx.oint [C.while_ c (C.block [ex b]); unit_node ctx]
	| For (v,lo,hi,up,b) ->
		let lo = d lo and hi = d hi in
		let cur = C.new_var ctx.m "i" ctx.oint and last = C.new_var ctx.m "n" ctx.oint in
		let cv = declare ctx v in
		let b = ex b in
		C.block ~t:ctx.oint [C.var_decl cur (Some (C.cast ctx.m ctx.oint lo)); C.var_decl last (Some (C.cast ctx.m ctx.oint hi));
			C.while_ (fir_call ctx C.t_bool (if up then "leB" else "geB") [C.local cur; C.local last])
				(C.block [decl cv (as_dyn ctx (C.local cur)); b;
					C.assign (C.local cur) (fir_call ctx ctx.oint (if up then "add" else "sub") [C.local cur; int ctx 1])]);
			unit_node ctx]
	| Assign (v,x) ->
		let x = d x in
		C.block ~t:ctx.oint [set (var ctx v) x; unit_node ctx]
	| Apply _ -> assert false

and tmp ctx n =
	let s = slot ctx "t" (C.ty n) in
	decl s n,get s

(* the subject of a switch on ints: a Haxe Int, one not among the cases if the int has more bits *)
and sw_int ctx x cases =
	let absent = List.fold_left (fun m (i,_) -> min m i) 0 cases - 1 in
	fir_call ctx C.t_int "swInt" [x; C.c_int absent]

(* on an int, or a block's tag; [body] compiles a case *)
and switch ctx x sw body =
	let cases l = List.map (fun (i,b) -> Json.JObject ["values",Json.JArray [Json.JObject ["int",Json.JString (string_of_int i)]]; "body",body b]) l in
	let fail () = match sw.fail with Some f -> body f | None -> fir_call ctx dyn "matchFailure" [] in
	(* no cases: the default alone (the JVM generator cannot have a switch without cases) *)
	let sw_node subject l = if l = [] then fail () else C.node "switch" dyn ["subject",subject; "cases",Json.JArray (cases l); "default",fail ()] in
	let on_int () = sw_node (sw_int ctx x sw.consts) sw.consts and on_tag () = sw_node (fir_call ctx C.t_int "tagI" [x]) sw.blocks in
	match sw.ints, sw.tags with
	| true,false -> on_int ()
	| false,true -> on_tag ()
	| _ -> C.ite ~t:dyn (fir_call ctx C.t_bool "isintB" [x]) (on_int ()) (Some (on_tag ()))

(* continuation-passing: statements that return the next step *)
and kont ctx k n = match k with
	| KVar kv -> C.ret (Some (fir_call ctx dyn "ret" [get kv; as_dyn ctx n]))
	| KMeta f ->
		(* f may drop its value, or use it twice: what it gets is a variable or a constant *)
		if trivial n then f n
		else let decl,x = tmp ctx (as_dyn ctx n) in C.block [decl; f x]

and kvalue ctx k = match k with
	| KVar kv -> get kv
	| KMeta f -> let v = slot ctx "v" dyn in lam ctx [v] (f (get v))

and share ctx k f = match k with
	| KVar _ -> f k
	| KMeta _ ->
		let kv = slot ctx "k" dyn in
		let d = decl kv (kvalue ctx k) in
		C.block [d; f (KVar kv)]

(* the value of an expression, given to [f] as a node that may be used anywhere *)
and value ?(copy=false) ctx e f =
	if direct [] e then begin
		let n = expr ctx [] e in
		if trivial n && not copy then f n
		else let decl,x = tmp ctx n in C.block [decl; f x]
	end else cps ctx e (KMeta f)

(* OCaml evaluates arguments from right to left. A variable is read when it comes, into a
   temporary, if an argument evaluated after it may assign it *)
and values ctx es f =
	let pure = function Var _ | Const _ | Fn _ -> true | _ -> false in
	let rec go acc = function
		| [] -> f acc
		| (e,later) :: rest -> value ~copy:(later && (match e with Var _ -> true | _ -> false)) ctx e (fun n -> go (n :: acc) rest)
	in
	(* paired with whether an argument left of it is not pure *)
	let rec mark seen = function
		| [] -> []
		| e :: rest -> (e,seen) :: mark (seen || not (pure e)) rest in
	go [] (List.rev (mark false es))

and cps ctx e k : C.node =
	if direct [] e then kont ctx k (expr ctx [] e)
	else match e with
	| Let (v,a,b) ->
		value ctx a (fun n ->
			let cv = declare ctx v in
			C.block [decl cv (as_dyn ctx n); cps ctx b k])
	| Letrec (binds,b) ->
		let decls = letrec_decls ctx binds in
		C.block (decls @ [cps ctx b k])
	| Apply (f,args) ->
		values ctx (f :: args) (fun ns ->
			let ns = List.map (as_dyn ctx) ns in
			let f = List.hd ns and args = List.tl ns in
			let call = match args with
				| [a] -> fir_call ctx dyn "app1" [f; a; kvalue ctx k]
				| [a;b] -> fir_call ctx dyn "app2" [f; a; b; kvalue ctx k]
				| [a;b;c] -> fir_call ctx dyn "app3" [f; a; b; c; kvalue ctx k]
				| _ -> fir_call ctx dyn "appN" [f; C.array_decl dyn args; kvalue ctx k] in
			C.ret (Some call))
	| Prim (Op "raise",[x]) -> value ctx x (fun n -> C.node "throw" dyn ["e",as_dyn ctx n])
	| Prim (p,args) -> values ctx args (fun ns -> kont ctx k (prim ctx p (List.map (as_dyn ctx) ns)))
	| If (c,a,b) ->
		share ctx k (fun k ->
			let branches cn = C.ite cn (cps ctx a k) (Some (cps ctx b k)) in
			if direct [] c then branches (cond ctx [] c)
			else value ctx c (fun n -> branches (truthy ctx n)))
	| Switch (s,sw) ->
		share ctx k (fun k -> value ctx s (fun n ->
			let decl,x = tmp ctx (as_dyn ctx n) in
			C.block [decl; switch_stmt ctx x sw k]))
	| StringSwitch (s,cases,fail) ->
		share ctx k (fun k -> value ctx s (fun n ->
			C.node "switch" C.t_void ["subject",switch_subject ctx cases (as_dyn ctx n);
				"cases",Json.JArray (List.map (fun (str,b) -> Json.JObject ["values",Json.JArray [Json.JObject ["string",Json.JString (latin1 str)]]; "body",cps ctx b k]) cases);
				"default",(match fail with Some f -> cps ctx f k | None -> C.ret (Some (fir_call ctx dyn "matchFailure" [])))]))
	| Catch (body,i,ps,h) ->
		share ctx k (fun k ->
			let pvs = List.map (declare ctx) ps in
			let hn = cps ctx h k in
			let j = slot ctx ("exit" ^ string_of_int i) dyn in
			Hashtbl.replace ctx.exits i (j,ctx.trys);
			C.block [decl j (lam ctx pvs hn); cps ctx body k])
	| Exit (i,args) ->
		let j,depth = Hashtbl.find ctx.exits i in
		let pops = List.init (ctx.trys - depth) (fun _ -> fir_call ctx C.t_void "popHandler" []) in
		values ctx args (fun ns -> C.block (pops @ [C.ret (Some (C.call dyn (get j) (List.map (as_dyn ctx) ns)))]))
	| Try (body,v,h) ->
		share ctx k (fun k ->
			let cv = declare ctx v in
			let hn = cps ctx h k in
			ctx.trys <- ctx.trys + 1;
			let bn = cps ctx body (KMeta (fun n ->
				let decl,x = tmp ctx (as_dyn ctx n) in
				C.block [decl; fir_call ctx C.t_void "popHandler" []; kont ctx k x])) in
			ctx.trys <- ctx.trys - 1;
			C.block [fir_call ctx C.t_void "pushHandler" [lam ctx [cv] hn]; bn])
	| Seq (a,b) ->
		if direct [] a then C.block [expr ctx [] a; cps ctx b k]
		else cps ctx a (KMeta (fun _ -> cps ctx b k))
	| While (c,b) ->
		share ctx k (fun k ->
			let loop = slot ctx "loop" dyn in
			let again = KMeta (fun _ -> C.ret (Some (fir_call ctx dyn "ret" [get loop; unit_node ctx]))) in
			let step cn = C.ite cn (cps ctx b again) (Some (kont ctx k (unit_node ctx))) in
			(* a loop's body runs more than once: its variables are its own *)
			let body = at ctx false (fun () -> if direct [] c then step (cond ctx [] c) else value ctx c (fun n -> step (truthy ctx n))) in
			let u = slot ctx "u" dyn in
			C.block [decl loop (C.null ctx.m dyn); set loop (lam ctx [u] body);
				C.ret (Some (fir_call ctx dyn "ret" [get loop; unit_node ctx]))])
	| For (v,lo,hi,up,b) ->
		(* the bounds from left to right, unlike arguments *)
		share ctx k (fun k -> values ctx [hi; lo] (fun ns -> match ns with
			| [hi; lo] ->
				let cur = slot ctx "i" ctx.oint and last = slot ctx "n" ctx.oint in
				let loop = slot ctx "loop" dyn in
				let again = KMeta (fun _ -> C.block [
					set cur (fir_call ctx ctx.oint (if up then "add" else "sub") [get cur; int ctx 1]);
					C.ret (Some (fir_call ctx dyn "ret" [get loop; unit_node ctx]))]) in
				let body = at ctx false (fun () ->
					let cv = declare ctx v in
					C.ite (fir_call ctx C.t_bool (if up then "leB" else "geB") [get cur; get last])
						(C.block [decl cv (as_dyn ctx (get cur)); cps ctx b again])
						(Some (kont ctx k (unit_node ctx)))) in
				let u = slot ctx "u" dyn in
				C.block [decl cur (C.cast ctx.m ctx.oint lo); decl last (C.cast ctx.m ctx.oint hi);
					decl loop (C.null ctx.m dyn); set loop (lam ctx [u] body);
					C.ret (Some (fir_call ctx dyn "ret" [get loop; unit_node ctx]))]
			| _ -> assert false))
	| Assign (v,x) -> value ctx x (fun n -> C.block [set (var ctx v) (as_dyn ctx n); kont ctx k (unit_node ctx)])
	| Var _ | Const _ | Fn _ -> assert false

and switch_stmt ctx x sw k =
	let cases l = List.map (fun (i,b) -> Json.JObject ["values",Json.JArray [Json.JObject ["int",Json.JString (string_of_int i)]]; "body",cps ctx b k]) l in
	let fail () = match sw.fail with Some f -> cps ctx f k | None -> C.ret (Some (fir_call ctx dyn "matchFailure" [])) in
	(* no cases: the default alone (the JVM generator cannot have a switch without cases) *)
	let sw_node subject l = if l = [] then fail () else C.node "switch" C.t_void ["subject",subject; "cases",Json.JArray (cases l); "default",fail ()] in
	let on_int () = sw_node (sw_int ctx x sw.consts) sw.consts and on_tag () = sw_node (fir_call ctx C.t_int "tagI" [x]) sw.blocks in
	match sw.ints, sw.tags with
	| true,false -> on_int ()
	| false,true -> on_tag ()
	| _ -> C.ite (fir_call ctx C.t_bool "isintB" [x]) (on_int ()) (Some (on_tag ()))

(* The program as an HXIR module: main runs [code] on the trampoline; an exception that nothing
   handles goes to [uncaught] (a static function of class [cls]) *)
let compile ~name ~file ~uncaught:(cls,fname) code =
	let m = C.create name in
	ignore (C.add_file m file);
	C.use m "obj";
	C.use m "dyn";
	let ctx = { m; fir = C.extern_class m "firrt.Fir"; externs = Hashtbl.create 8; vars = Hashtbl.create 256;
		globals = Hashtbl.create 16; exits = Hashtbl.create 16; trys = 0; top = true; nest = 0; frame = None;
		oint = C.t_inst (C.extern_class m ~what:"typedef" "firrt.OInt") [] } in
	let k = slot ctx "k" dyn in
	let prog = lam ctx [k] (cps ctx code (KVar k)) in
	let entry = C.func m "main" [] C.t_void
		(C.static_call m C.t_void ctx.fir "main" [prog; C.static_field dyn (extern ctx cls) fname]) in
	m,entry
