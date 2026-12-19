(* OCaml to HXIR.

   OCaml's own compiler (compiler-libs) parses, types and translates the program to Lambda, as
   ocamlc does; so it does for the modules of the standard library the program needs, from their
   sources. Lambda goes to Fir, and Fir to HXIR (../fir). External primitives (the caml_ functions) are static
   functions of ocamlrt.Prims (rt/ocamlrt/Prims.hx); one it does not have raises Failure when it is
   called.

   compiler-libs and the Haxe compiler both have modules named Lexer, Parser, Typecore...: they link
   together because Haxe's library is wrapped (src/dune), its modules being Haxe.Lexer etc. here. *)

open Lambda
module Fir = Firkit.Fir
module FirGen = Firkit.FirGen

let prims_class = "ocamlrt.Prims"

exception Unsupported of string

(* Lambda to Fir *)

let vars : (string,Fir.var) Hashtbl.t = Hashtbl.create 1024

let var id =
	let key = Ident.unique_name id in
	match Hashtbl.find_opt vars key with
	| Some v -> v
	| None -> let v = Fir.fresh (Ident.name id) in Hashtbl.replace vars key v; v

let available : (string,unit) Hashtbl.t = Hashtbl.create 256
let deps : string list ref = ref []

let float_const s =
	let f = float_of_string s in
	Printf.sprintf "%.17g" f

(* ints of 32 bits; past that, an int constant is built (caml_int_const) *)
let wrap32 i = ((i + 0x80000000) land 0xFFFFFFFF) - 0x80000000

let rec const = function
	| Const_base (Asttypes.Const_int i) -> Fir.CInt (wrap32 i)
	| Const_base (Const_char c) -> CInt (Char.code c)
	| Const_base (Const_string (s,_,_)) -> CString s
	| Const_base (Const_float s) -> CFloat (float_const s)
	| Const_base (Const_int32 i) -> CInt (Int32.to_int i)
	| Const_base (Const_int64 i) -> CInt (wrap32 (Int64.to_int i))
	| Const_base (Const_nativeint i) -> CInt (wrap32 (Nativeint.to_int i))
	| Const_block (tag,l) -> CBlock (tag,List.map const l)
	| Const_float_array [] -> CBlock (0,[])
	| Const_float_array l -> CBlock (Obj.double_array_tag,List.map (fun s -> Fir.CFloat (float_const s)) l)
	| Const_immstring s -> CString s

(* an int64: haxe.Int64, from its two halves *)
let rec int64 i =
	let half x = Fir.Const (CInt (wrap32 (Int64.to_int x))) in
	ext "caml_int64_make" [half (Int64.shift_right i 32); half (Int64.logand i 0xFFFFFFFFL)]

and ext name args =
	if Hashtbl.mem available name then Fir.Prim (Ext (prims_class,name),args)
	else Fir.Prim (Ext (prims_class,"caml_missing"),[Fir.Const (CString name); Fir.Prim (OpN ("makeblock",0),args)])

and op name args = Fir.Prim (Op name,args)

(* an int past 32 bits: as many as the target has (63 or 32), from its halves *)
and big_int i =
	let half x = Fir.Const (CInt (wrap32 x)) in
	ext "caml_int_const" [half (i asr 32); half i]

(* a structured constant; one holding an int64 (haxe.Int64, not a Fir constant) or an int past 32
   bits is built *)
and const_exp c =
	let rec built = function
		| Const_base (Const_int64 _) -> true
		| Const_base (Const_int i) -> wrap32 i <> i
		| Const_block (_,l) -> List.exists built l
		| _ -> false in
	match c with
	| Const_base (Const_int64 i) -> int64 i
	| Const_base (Const_int i) when wrap32 i <> i -> big_int i
	| Const_block (tag,l) when built c -> Fir.Prim (OpN ("makeblock",tag),List.map const_exp l)
	| c -> Fir.Const (const c)

let rec exp (l : lambda) : Fir.exp =
	match l with
	| Lvar id | Lmutvar id -> Var (var id)
	| Lconst c -> const_exp c
	| Lapply ap -> Apply (exp ap.ap_func,List.map exp ap.ap_args)
	| Lfunction f -> Fn (func f)
	| Llet (_,_,id,a,b) -> Let (var id,exp a,exp b)
	| Lmutlet (_,id,a,b) -> Let (var id,exp a,exp b)
	| Lletrec (binds,body) -> Letrec (List.map (fun b -> var b.id,func b.def) binds,exp body)
	| Lprim (p,args,_) -> prim p (List.map exp args)
	| Lswitch (e,sw,_) ->
		Switch (exp e,{ consts = List.map (fun (i,x) -> i,exp x) sw.sw_consts;
			blocks = List.map (fun (i,x) -> i,exp x) sw.sw_blocks; fail = Option.map exp sw.sw_failaction;
			ints = sw.sw_numconsts > 0; tags = sw.sw_numblocks > 0 })
	| Lstringswitch (e,cases,fail,_) -> StringSwitch (exp e,List.map (fun (s,x) -> s,exp x) cases,Option.map exp fail)
	| Lstaticraise (i,args) -> Exit (i,List.map exp args)
	| Lstaticcatch (body,(i,params),h) -> Catch (exp body,i,List.map (fun (id,_) -> var id) params,exp h)
	| Ltrywith (body,id,h) -> Try (exp body,var id,exp h)
	| Lifthenelse (c,a,b) -> If (exp c,exp a,exp b)
	| Lsequence (a,b) -> Seq (exp a,exp b)
	| Lwhile (c,b) -> While (exp c,exp b)
	| Lfor (id,lo,hi,dir,b) -> For (var id,exp lo,exp hi,dir = Asttypes.Upto,exp b)
	| Lassign (id,e) -> Assign (var id,exp e)
	| Lsend (kind,met,obj,args,_) ->
		(* the method from the object's table: by its index (self), or by its label *)
		let o = Fir.fresh "obj" in
		let f = (match kind with
			| Self -> op "fieldc" [Prim (OpN ("field",0),[Var o]); exp met]
			| Public | Cached -> ext "caml_get_public_method" [Var o; exp met]) in
		Let (o,exp obj,Apply (f,Var o :: List.map exp args))
	| Levent (e,_) -> exp e
	| Lifused (_,e) -> exp e

and func (f : lfunction) : Fir.fn =
	(match f.kind with Curried -> () | Tupled -> raise (Unsupported "tupled function"));
	{ params = List.map (fun (id,_) -> var id) f.params; body = exp f.body }

and prim p args : Fir.exp =
	let fop name = op name args in
	let a1 () = match args with [a] -> a | _ -> assert false in
	(* the effect primitives take the continuation: the runtime gives them as functions to apply *)
	let eff name = Fir.Apply (ext "caml_effect" [Const (CString name)],args) in
	match p with
	| Pbytes_to_string -> fop "bytesToString"
	| Pbytes_of_string -> fop "bytesOfString"
	| Pignore -> fop "ignore"
	| Pgetglobal id ->
		if Ident.is_predef id then ext "caml_predef" [Const (CString (Ident.name id))]
		else begin
			let name = Ident.name id in
			if not (List.mem name !deps) then deps := name :: !deps;
			Prim (Global name,[])
		end
	| Psetglobal id -> Prim (SetGlobal (Ident.name id),args)
	| Pmakeblock (tag,_,_) -> Prim (OpN ("makeblock",tag),args)
	| Pfield (i,_,_) | Pfloatfield i -> Prim (OpN ("field",i),args)
	| Pfield_computed -> fop "fieldc"
	| Psetfield (i,_,_) | Psetfloatfield (i,_) -> Prim (OpN ("setfield",i),args)
	| Psetfield_computed _ -> fop "setfieldc"
	| Pduprecord _ -> fop "copy"
	| Pccall d -> ext d.prim_name args
	| Praise _ -> fop "raise"
	| Psequand -> (match args with [a;b] -> If (a,b,Const (CInt 0)) | _ -> assert false)
	| Psequor -> (match args with [a;b] -> If (a,Const (CInt 1),b) | _ -> assert false)
	| Pnot -> fop "not"
	| Pnegint -> fop "neg" | Paddint -> fop "add" | Psubint -> fop "sub" | Pmulint -> fop "mul"
	| Pdivint Safe -> ext "caml_div" args | Pdivint Unsafe -> fop "divu"
	| Pmodint Safe -> ext "caml_mod" args | Pmodint Unsafe -> fop "modu"
	| Pandint -> fop "land" | Porint -> fop "lor" | Pxorint -> fop "lxor"
	| Plslint -> fop "lsl" | Plsrint -> fop "lsr" | Pasrint -> fop "asr"
	| Pintcomp c -> fop (match c with Ceq -> "eq" | Cne -> "ne" | Clt -> "lt" | Cgt -> "gt" | Cle -> "le" | Cge -> "ge")
	| Pcompare_ints -> fop "compareInt"
	| Pcompare_floats -> fop "compareFloat"
	| Poffsetint n -> Prim (OpN ("offsetint",n),args)
	| Poffsetref n -> Prim (OpN ("offsetref",n),args)
	| Pintoffloat -> fop "intoffloat" | Pfloatofint -> fop "floatofint"
	| Pnegfloat -> fop "fneg" | Pabsfloat -> fop "fabs"
	| Paddfloat -> fop "fadd" | Psubfloat -> fop "fsub" | Pmulfloat -> fop "fmul" | Pdivfloat -> fop "fdiv"
	| Pfloatcomp c -> fop (match c with
		| CFeq -> "feq" | CFneq -> "fne" | CFlt -> "flt" | CFnlt -> "fnlt" | CFgt -> "fgt" | CFngt -> "fngt"
		| CFle -> "fle" | CFnle -> "fnle" | CFge -> "fge" | CFnge -> "fnge")
	| Pstringlength -> fop "strlength" | Pstringrefu -> fop "strget" | Pstringrefs -> ext "caml_string_get" args
	| Pbyteslength -> fop "byteslength" | Pbytesrefu -> fop "bytesget" | Pbytessetu -> fop "bytesset"
	| Pbytesrefs -> ext "caml_bytes_get" args | Pbytessets -> ext "caml_bytes_set" args
	| Pmakearray (Pfloatarray,_) when args <> [] -> Prim (OpN ("makeblock",Obj.double_array_tag),args)
	| Pmakearray _ -> Prim (OpN ("makeblock",0),args)
	| Pduparray _ -> fop "copy"
	| Parraylength _ -> fop "arraylength"
	| Parrayrefu _ -> fop "arrayget" | Parraysetu _ -> fop "arrayset"
	| Parrayrefs _ -> ext "caml_array_get" args | Parraysets _ -> ext "caml_array_set" args
	| Pisint -> fop "isint"
	| Pisout -> fop "isout"
	| Pctconst Int_size -> ext "caml_int_size" [Const (CInt 0)] (* the target's: 63 or 32 *)
	| Pctconst c ->
		Const (CInt (match c with
			| Big_endian -> 0 | Word_size -> 32 | Int_size -> 32 | Max_wosize -> 0x3FFFFF
			| Ostype_unix -> 1 | Ostype_win32 | Ostype_cygwin -> 0 | Backend_type -> 1))
	| Popaque -> a1 ()
	| Ppoll -> Const (CInt 0)
	| Patomic_load _ -> Prim (OpN ("field",0),args)
	| Patomic_exchange -> ext "caml_atomic_exchange" args
	| Patomic_cas -> ext "caml_atomic_cas" args
	| Patomic_fetch_add -> ext "caml_atomic_fetch_add" args
	| Pdls_get -> ext "caml_domain_dls_get" args
	| Pbintofint b -> ext ("caml_" ^ bint b ^ "_of_int") args
	| Pintofbint b -> ext ("caml_" ^ bint b ^ "_to_int") args
	| Pnegbint b -> ext ("caml_" ^ bint b ^ "_neg") args
	| Paddbint b -> ext ("caml_" ^ bint b ^ "_add") args
	| Psubbint b -> ext ("caml_" ^ bint b ^ "_sub") args
	| Pmulbint b -> ext ("caml_" ^ bint b ^ "_mul") args
	| Pdivbint { size } -> ext ("caml_" ^ bint size ^ "_div") args
	| Pmodbint { size } -> ext ("caml_" ^ bint size ^ "_mod") args
	| Pandbint b -> ext ("caml_" ^ bint b ^ "_and") args
	| Porbint b -> ext ("caml_" ^ bint b ^ "_or") args
	| Pxorbint b -> ext ("caml_" ^ bint b ^ "_xor") args
	| Plslbint b -> ext ("caml_" ^ bint b ^ "_shift_left") args
	| Plsrbint b -> ext ("caml_" ^ bint b ^ "_shift_right_unsigned") args
	| Pasrbint b -> ext ("caml_" ^ bint b ^ "_shift_right") args
	| Pcvtbint (a,b) -> ext ("caml_" ^ bint b ^ "_of_" ^ bint a) args
	| Pbintcomp (b,c) -> ext ("caml_" ^ bint b ^ "_" ^ (match c with Ceq -> "eq" | Cne -> "ne" | Clt -> "lt" | Cgt -> "gt" | Cle -> "le" | Cge -> "ge")) args
	| Pcompare_bints b -> ext ("caml_" ^ bint b ^ "_compare") args
	| Pperform -> eff "perform" | Preperform -> eff "reperform"
	| Prunstack -> eff "runstack" | Presume -> eff "resume"
	(* as the bytecode compiler has them *)
	| Pbigarrayref (_,n,_,_) -> ext ("caml_ba_get_" ^ string_of_int n) args
	| Pbigarrayset (_,n,_,_) -> ext ("caml_ba_set_" ^ string_of_int n) args
	| Pbigarraydim n -> ext ("caml_ba_dim_" ^ string_of_int n) args
	| Pstring_load_16 _ -> ext "caml_string_get16" args
	| Pstring_load_32 _ -> ext "caml_string_get32" args
	| Pstring_load_64 _ -> ext "caml_string_get64" args
	| Pbytes_load_16 _ -> ext "caml_bytes_get16" args
	| Pbytes_load_32 _ -> ext "caml_bytes_get32" args
	| Pbytes_load_64 _ -> ext "caml_bytes_get64" args
	| Pbytes_set_16 _ -> ext "caml_bytes_set16" args
	| Pbytes_set_32 _ -> ext "caml_bytes_set32" args
	| Pbytes_set_64 _ -> ext "caml_bytes_set64" args
	| Pbigstring_load_16 _ -> ext "caml_ba_uint8_get16" args
	| Pbigstring_load_32 _ -> ext "caml_ba_uint8_get32" args
	| Pbigstring_load_64 _ -> ext "caml_ba_uint8_get64" args
	| Pbigstring_set_16 _ -> ext "caml_ba_uint8_set16" args
	| Pbigstring_set_32 _ -> ext "caml_ba_uint8_set32" args
	| Pbigstring_set_64 _ -> ext "caml_ba_uint8_set64" args
	| Pbswap16 -> ext "caml_bswap16" args
	| Pbbswap b -> ext ("caml_" ^ bint b ^ "_bswap") args
	| Pint_as_pointer -> a1 ()

and bint = function Primitive.Pnativeint -> "nativeint" | Pint32 -> "int32" | Pint64 -> "int64"

(* Compiling units *)

let stdlib_dir = Config.standard_library

(* where the stdlib's sources go to be compiled, while a program is *)
let tmpdir = ref ""

let read_file f = In_channel.with_open_bin f In_channel.input_all
let write_file f s = Out_channel.with_open_bin f (fun oc -> Out_channel.output_string oc s)

(* the source of a unit of the standard library, under the file name its module name gives *)
let stdlib_source name =
	let base =
		if String.starts_with ~prefix:"Stdlib__" name then String.sub name 8 (String.length name - 8)
		else name in
	let base = String.uncapitalize_ascii base in
	let ml = Filename.concat stdlib_dir (base ^ ".ml") in
	if not (Sys.file_exists ml) then failwith ("No source for the module " ^ name);
	let prefix = Filename.concat !tmpdir (String.uncapitalize_ascii name) in
	let src = read_file ml in
	(* stdlib.ml: the aliases are to the units (expand_module_aliases.awk) *)
	let src = if name <> "Stdlib" then src else
		String.concat "\n" (List.map (fun line ->
			match String.split_on_char '=' line with
			| [l;r] when String.starts_with ~prefix:"module " l && String.trim r = String.trim (String.sub l 7 (String.length l - 7)) ->
				Printf.sprintf "module %s = Stdlib__%s" (String.trim r) (String.trim r)
			| _ -> line) (String.split_on_char '\n' src)) in
	write_file (prefix ^ ".ml") src;
	let mli = Filename.concat stdlib_dir (base ^ ".mli") in
	if Sys.file_exists mli then write_file (prefix ^ ".mli") (read_file mli);
	prefix ^ ".ml"

let compile_unit ~stdlib name source =
	(* as the standard library's Makefile compiles them (stdlib/Compflags) *)
	let labels = String.ends_with ~suffix:"Labels" name || name = "Stdlib__Float" in
	Clflags.nopervasives := stdlib && (name = "Stdlib" || name = "CamlinternalFormatBasics");
	Clflags.transparent_modules := stdlib && (name = "Stdlib" || labels);
	Clflags.classic := stdlib && labels;
	Clflags.principal := stdlib;
	let prefix = Filename.remove_extension source in
	let u = Unit_info.make ~check_modname:false ~source_file:source Unit_info.Impl prefix in
	Compile_common.with_info ~native:false ~tool_name:"ocaml2hxir" ~dump_ext:"lambda" u (fun info ->
		let ast = Compile_common.parse_impl info in
		let typed = Compile_common.typecheck_impl info ast in
		let prog = Translmod.transl_implementation (Unit_info.modname u) (typed.structure,typed.coercion) in
		let code = Simplif.simplify_lambda prog.code in
		deps := [];
		Ident.Set.iter (fun id -> deps := Ident.name id :: !deps) prog.required_globals;
		let fir = exp code in
		fir,!deps)

let load_prims prims =
	Hashtbl.reset available;
	let re = Str.regexp "function \\(caml_[a-zA-Z0-9_]+\\)" in
	let text = read_file prims in
	let rec scan i = match Str.search_forward re text i with
		| j -> Hashtbl.replace available (Str.matched_group 1 text) (); scan (j + 1)
		| exception Not_found -> () in
	scan 0

(* [src] as an HXIR module and its entry, the primitives being those [prims] (Prims.hx) defines *)
let compile ~prims src =
	load_prims prims;
	Clflags.dont_write_files := true;
	Clflags.native_code := false;
	Clflags.debug := false;
	Compmisc.init_path ();
	Env.reset_cache ();
	let units = ref [] and seen = Hashtbl.create 16 in
	let rec visit ~stdlib name source =
		Hashtbl.replace seen name ();
		let code,ds = compile_unit ~stdlib name source in
		List.iter (fun d -> if not (Hashtbl.mem seen d) then visit ~stdlib:true d (stdlib_source d)) (List.rev ds);
		units := (name,code) :: !units
	in
	tmpdir := Filename.temp_dir "ocaml2hxir" "";
	let cleanup () =
		Array.iter (fun f -> try Sys.remove (Filename.concat !tmpdir f) with Sys_error _ -> ()) (Sys.readdir !tmpdir);
		try Sys.rmdir !tmpdir with Sys_error _ -> () in
	Fun.protect ~finally:cleanup (fun () ->
		let main = String.capitalize_ascii (Filename.remove_extension (Filename.basename src)) in
		visit ~stdlib:false main src;
		if not (Hashtbl.mem seen "Std_exit") then visit ~stdlib:true "Std_exit" (stdlib_source "Std_exit");
		let code = List.fold_left (fun acc (_,c) -> Fir.Seq (acc,c)) Fir.unit (List.rev !units) in
		let name = Hxirkit.Hxir.legal_name main in
		(* a module of the target: a letter first *)
		let name = match name.[0] with 'a'..'z' | 'A'..'Z' -> name | _ -> "M" ^ name in
		FirGen.compile ~name ~file:src ~uncaught:(prims_class,"fatal") code)
