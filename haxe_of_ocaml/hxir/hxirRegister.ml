(* Links HXIR into the compiler (HxirHooks): --hxir, --hxir-out, and the source files of the
   frontends linked in. *)
let () = HxirHooks.hooks := Some {
	is_source = (fun file -> HxirLoader.frontend_of file <> None);
	class_paths = (fun _ -> [HxirLoader.runtime ()]);
	load = (fun tctx file -> ignore (HxirLoader.load tctx file));
	write = HxirWriter.write;
	coverage = HxirWriter.coverage;
}
