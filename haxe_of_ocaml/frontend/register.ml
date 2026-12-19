(* The compiler takes a .ml file on its command line (or after --hxir): it is compiled through HXIR
   by ocaml2hxir.ml, with the runtime (HxirLoader.runtime) on the class path; ocaml2hxir calls the
   primitives its Prims.hx has. *)

let read file =
	let fail msg = Haxe.Error.raise_typing_error (String.trim msg) { Haxe.Globals.pfile = file; pmin = 0; pmax = 0 } in
	let prims = List.fold_left Filename.concat (HxirLoader.runtime ()) ["ocamlrt";"Prims.hx"] in
	match Ocaml2hxir.compile ~prims file with
	| m,entry -> Hxirkit.Hxir.to_json ~entry m
	| exception Ocaml2hxir.Unsupported what -> fail ("not supported: " ^ what)
	| exception e ->
		match Location.error_of_exn e with
		| Some (`Ok err) -> fail (Format.asprintf "%a" Location.print_report err)
		| _ -> raise e

let () =
	HxirLoader.(frontends := { ext = ".ml"; read } :: !frontends)
