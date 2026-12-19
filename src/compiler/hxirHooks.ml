(* HXIR (Haxe IR) is not part of the compiler: a program that links it in (haxe_of_ocaml) sets
   these, and --hxir and --hxir-out are refused without it. *)
type t = {
	(* a source file of a frontend linked in, which the command line takes as it takes a Haxe file *)
	is_source : string -> bool;
	(* the class paths that loading an HXIR module (or such a source file) needs *)
	class_paths : string -> string list;
	load : Typecore.typer -> string -> unit;
	write : Common.context -> string -> unit;
	coverage : Common.context -> string -> unit;
}

let hooks : t option ref = ref None

let get () = match !hooks with
	| Some h -> h
	| None -> raise (Arg.Bad "HXIR is not linked into this compiler")
