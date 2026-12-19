(* Building HXIR 0.4 modules from a frontend written in OCaml.

   A frontend makes a [m] (one module), allocates variables and declarations in it, builds
   expression nodes with the functions below, and writes the module with [to_json]. The
   builder keeps the bookkeeping HXIR needs (unique variable and declaration ids, the file
   table, the tiers used), so a frontend only decides what the program means. *)

open Json

(* the same JSON values the loader reads: a module is handed over in memory, or written as a .hxir file *)

type ty = Json.t
type pos = { file : int; lo : int; hi : int }
type var = { vid : int; vname : string; vt : ty; vmut : bool }
type node = Json.t

let no_pos = { file = 0; lo = 0; hi = 0 }

(* Types *)
let t_int = JString "int" and t_float = JString "float" and t_bool = JString "bool"
and t_string = JString "string" and t_void = JString "void" and t_dyn = JString "dyn" and t_any = JString "any"
let t_array t = JObject ["array", t]
let t_null t = JObject ["null", t]
let t_inst d args = JObject ["inst", JObject ["decl", JInt d; "args", JArray args]]
let t_fn params ret = JObject ["fn", JObject ["params", JArray params; "ret", ret]]
let t_param i = JObject ["param", JInt i]

(* Names: legal Haxe-target identifiers, so modules need no `hxir lower --target haxe` *)
let reserved = ["abstract";"break";"case";"cast";"catch";"class";"continue";"default";"do";"dynamic";
  "else";"enum";"extends";"extern";"false";"final";"for";"function";"if";"implements";"import";"in";
  "inline";"interface";"macro";"new";"null";"operator";"overload";"override";"package";"private";
  "public";"return";"static";"switch";"this";"throw";"true";"try";"typedef";"untyped";"using";"var";
  "while";"trace";"super";"main"]

let legal_name s =
  let b = Buffer.create (String.length s) in
  String.iter (fun c -> match c with
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> Buffer.add_char b c
    | '-' -> Buffer.add_char b '_'
    | c -> Buffer.add_string b (Printf.sprintf "_%02x" (Char.code c))) s;
  let s = Buffer.contents b in
  let s = if s = "" || (match s.[0] with '0'..'9' -> true | _ -> false) then "_" ^ s else s in
  if List.mem s reserved then s ^ "_" else s

(* Modules *)
type m = {
  mname : string;
  mutable files : string list;            (* reversed *)
  mutable decls : (int * Json.t) list;    (* reversed *)
  mutable next_decl : int;
  mutable next_var : int;
  mutable uses : string list;
  mutable names : (string, int) Hashtbl.t; (* declaration names in use, to keep them unique *)
}

let create name = { mname = name; files = []; decls = []; next_decl = 0; next_var = 0; uses = []; names = Hashtbl.create 16 }

let add_file m f =
  let rec find i = function [] -> None | x :: l -> if x = f then Some i else find (i - 1) l in
  match find (List.length m.files - 1) m.files with
  | Some i -> i
  | None -> m.files <- f :: m.files; List.length m.files - 1

let use m tier = if not (List.mem tier m.uses) then m.uses <- m.uses @ [tier]

let new_var m ?(mut = true) name t =
  let v = { vid = m.next_var; vname = legal_name name; vt = t; vmut = mut } in
  m.next_var <- m.next_var + 1; v

(* a unique, legal declaration name *)
let decl_name m name =
  let base = legal_name name in
  (* a numbered name is in use too: k' (k_27) and the 27th k are not the same *)
  let rec go n =
    let c = if n = 0 then base else Printf.sprintf "%s_%d" base n in
    if n > 0 && Hashtbl.mem m.names c then go (n + 1)
    else begin
      Hashtbl.replace m.names base (n + 1);
      if n > 0 then Hashtbl.replace m.names c 1;
      c
    end in
  go (try Hashtbl.find m.names base with Not_found -> 0)

let reserve m = let id = m.next_decl in m.next_decl <- id + 1; id
let define m id fields = m.decls <- (id, JObject (("id", JInt id) :: fields)) :: m.decls

let pos_json p = JArray [JInt p.file; JInt p.lo; JInt p.hi]
let var_json v = JObject (["id", JInt v.vid; "name", JString v.vname; "t", v.vt] @ (if v.vmut then ["mut", JBool true] else []))

let func m ?(id = reserve m) ?(pos = no_pos) ?(attrs = []) name params ret body =
  define m id ["name", JString (decl_name m name); "kind", JString "func"; "tparams", JArray []; "pos", pos_json pos;
               "params", JArray (List.map var_json params); "ret", ret; "body", body; "attrs", JObject attrs];
  id

let global m ?(id = reserve m) ?(pos = no_pos) ?(mut = true) name t init =
  define m id ["name", JString (decl_name m name); "kind", JString "global"; "tparams", JArray []; "pos", pos_json pos;
               "t", t; "mut", JBool mut; "init", (match init with Some e -> e | None -> JNull)];
  id

(* a class Haxe already has (host tier): its module and full path *)
let extern_class m ?(what = "class") path =
  use m "host";
  let id = reserve m in
  let name = match List.rev (String.split_on_char '.' path) with n :: _ -> n | [] -> path in
  let modname = match String.split_on_char '.' path |> List.rev with
    | _ :: pack -> String.concat "." (List.rev pack @ [name]) | [] -> path in
  define m id ["name", JString name; "kind", JString "extern"; "tparams", JArray []; "pos", pos_json no_pos;
               "host", JString "haxe"; "what", JString what; "module", JString modname; "path", JString path];
  id

let to_json ?entry m =
  JObject ["hxir", JString "0.4"; "module", JString m.mname; "tier", JString "high"; "lowered", JArray [];
       "uses", JArray (List.map (fun s -> JString s) m.uses); "profile", JObject ["floatToString", JString "host"];
       "files", JArray (List.rev_map (fun s -> JString s) m.files);
       "entry", (match entry with Some i -> JInt i | None -> JNull);
       "decls", JArray (List.rev_map snd m.decls |> List.sort (fun a b ->
         match a, b with JObject (("id", JInt x) :: _), JObject (("id", JInt y) :: _) -> compare x y | _ -> 0))]

(* Expressions: each node carries its type, so parents can ask with [ty] *)
let node ?(pos = no_pos) k t slots = JObject (["k", JString k; "t", t; "p", pos_json pos] @ slots)
let ty = function JObject (_ :: ("t", t) :: _) -> t | _ -> t_dyn

let c_int ?pos i = node ?pos "const" t_int ["c", JObject ["int", JString (string_of_int i)]]
(* a float literal always looks like one ("2.0", not "2"): some targets keep integers apart *)
let c_float ?pos s =
  let s = if String.exists (function '.' | 'e' | 'E' | 'n' | 'i' -> true | _ -> false) s then s else s ^ ".0" in
  node ?pos "const" t_float ["c", JObject ["float", JString s]]
let c_bool ?pos b = node ?pos "const" t_bool ["c", JObject ["bool", JBool b]]
let c_string ?pos s = node ?pos "const" t_string ["c", JObject ["string", JString s]]
let null m ?pos t = use m "dyn"; node ?pos "null" t []
let local ?pos v = node ?pos "local" v.vt ["v", var_json v]
let var_decl ?pos v init = node ?pos "varDecl" t_void ["v", var_json v; "init", (match init with Some e -> e | None -> JNull)]
let block ?pos ?t es =
  let t = match t with Some t -> t | None -> (match List.rev es with [] -> t_void | e :: _ -> ty e) in
  node ?pos "block" t ["es", JArray es]
let ite ?pos ?(t = t_void) c a b = node ?pos "ite" t ["cond", c; "then", a; "else", (match b with Some e -> e | None -> JNull)]
let while_ ?pos c body = node ?pos "while" t_void ["cond", c; "body", body]
let ret ?pos e = node ?pos "ret" t_void ["e", (match e with Some e -> e | None -> JNull)]
let brk ?pos () = node ?pos "brk" t_void []
let cont ?pos () = node ?pos "cont" t_void []
let binop ?pos op t a b = node ?pos "binop" t ["op", JString op; "a", a; "b", b]
let unop ?pos op t a = node ?pos "unop" t ["op", JString op; "a", a]
let assign ?pos lhs rhs = node ?pos "assign" t_void ["lhs", lhs; "rhs", rhs]
let call ?pos t f args = node ?pos "call" t ["f", f; "args", JArray args]
let call_decl ?pos t d args = node ?pos "callDecl" t ["decl", JInt d; "targs", JArray []; "args", JArray args]
let decl_ref ?pos t d = node ?pos "declRef" t ["decl", JInt d]
let lambda ?pos params ret body =
  node ?pos "lambda" (t_fn (List.map (fun v -> v.vt) params) ret) ["params", JArray (List.map var_json params); "ret", ret; "body", body]
let global_ref ?pos t d = node ?pos "global" t ["decl", JInt d]
let array_decl ?pos t es = node ?pos "arrayDecl" (t_array t) ["es", JArray es]
let index ?pos t a i = node ?pos "index" t ["a", a; "i", i]
let intrinsic ?pos t name args = node ?pos "intrinsic" t ["name", JString name; "args", JArray args]
let throw ?pos e = node ?pos "throw" t_void ["e", e]
let try_catch ?pos ?(t = t_void) body handlers =
  node ?pos "tryCatch" t ["body", body; "handlers", JArray (List.map (fun (v, h) -> JObject ["v", var_json v; "body", h]) handlers)]
let cast m ?pos t e = use m "dyn"; node ?pos "cast" t ["e", e]
let static_call m ?pos t cls name args =
  ignore m; node ?pos "externCall" t ["decl", JInt cls; "name", JString name; "static", JBool true; "recv", JNull; "targs", JArray []; "args", JArray args]
let method_call ?pos t cls recv name args =
  node ?pos "externCall" t ["decl", JInt cls; "name", JString name; "static", JBool false; "recv", recv; "targs", JArray []; "args", JArray args]
let static_field ?pos t cls name =
  node ?pos "externField" t ["decl", JInt cls; "name", JString name; "static", JBool true; "recv", JNull; "targs", JArray []]

let to_file ?entry m file =
  let oc = open_out_bin file in
  let w = Json.write_json (output_string oc) in
  w (to_json ?entry m);
  close_out oc
