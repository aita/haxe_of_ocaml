(* Fir: a functional IR for frontends of languages with first-class functions, exceptions and deep
   recursion. It is close to OCaml's Lambda: values are uniform (ints, floats, strings,
   blocks, closures), booleans are the ints 0 and 1, and unit is 0. FirGen turns a program into
   HXIR in continuation-passing style, run by a trampoline: the target's stack never holds more
   than a bounded number of frames, so recursion is as deep as memory allows. *)

type var = { id : int; name : string }

let next = ref 0
let fresh name = incr next; { id = !next; name }

type const =
	| CInt of int
	| CFloat of string
	| CString of string (* bytes *)
	| CBlock of int * const list

type prim =
	| Op of string        (* an operation of FirGen's own: see firGen.ml *)
	| OpN of string * int (* one with a number: makeblock tag, field i, setfield i, offsetint n, offsetref n *)
	| Ext of string * string (* a static function of the runtime: class path, name; it does not call back *)
	| Global of string    (* a module-level value: a compilation unit *)
	| SetGlobal of string

type exp =
	| Var of var
	| Const of const
	| Let of var * exp * exp
	| Letrec of (var * fn) list * exp
	| Fn of fn
	| Apply of exp * exp list (* any number of arguments: a function takes as many as it has parameters *)
	| Prim of prim * exp list
	| If of exp * exp * exp
	| Switch of exp * switch
	| StringSwitch of exp * (string * exp) list * exp option
	| Catch of exp * int * var list * exp (* body, where Exit (i,args) goes to the handler with args *)
	| Exit of int * exp list
	| Try of exp * var * exp
	| Seq of exp * exp
	| While of exp * exp
	| For of var * exp * exp * bool * exp (* upward when true *)
	| Assign of var * exp

and fn = { params : var list; body : exp }

(* on an int, or on the tag of a block; [ints] and [tags] say whether the value may be either *)
and switch = { consts : (int * exp) list; blocks : (int * exp) list; fail : exp option; ints : bool; tags : bool }

let unit = Const (CInt 0)

(* A program: what runs, in order (the units' initialisation), and the globals it uses *)
type program = { globals : string list; code : exp }
