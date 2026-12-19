(* the standard library: Format, Buffer, Map/Set, sorting, Int64, Lazy, Seq, Scanf *)
module SMap = Map.Make (String)
module ISet = Set.Make (Int)

let () =
  let m = List.fold_left (fun m (k, v) -> SMap.add k v m) SMap.empty ["b", 2; "a", 1; "c", 3] in
  SMap.iter (fun k v -> Printf.printf "%s=%d " k v) m;
  print_newline ();
  let s = ISet.of_list [5; 3; 9; 3; 1] in
  print_endline (String.concat " " (List.map string_of_int (ISet.elements s)))

let () =
  let a = [| 5; 2; 8; 1; 9; 3 |] in
  Array.sort compare a;
  Array.iter (Printf.printf "%d ") a;
  print_newline ();
  let l = List.stable_sort (fun (a, _) (b, _) -> compare a b) [2, "x"; 1, "y"; 2, "z"; 1, "w"] in
  List.iter (fun (n, s) -> Printf.printf "%d%s " n s) l;
  print_newline ()

let () =
  let b = Buffer.create 4 in
  for i = 1 to 5 do Buffer.add_string b (string_of_int i); Buffer.add_char b ',' done;
  print_endline (Buffer.contents b);
  print_endline (String.uppercase_ascii "hello" ^ String.make 3 '!');
  print_endline (String.concat "|" (String.split_on_char ' ' "a b  c"));
  Printf.printf "%S %C %5.2f %-5d| %x %o %e\n" "q\"s" 'c' 3.14159 42 255 8 12345.678

let () =
  Format.printf "@[<v 2>box:@,%d@,%s@]@." 1 "two";
  Format.printf "%a@." (Format.pp_print_list ~pp_sep:(fun f () -> Format.fprintf f ";@ ") Format.pp_print_int) [1; 2; 3];
  print_endline (Format.asprintf "%d-%s" 7 "x")

let () =
  let x = Int64.(add (mul 1000000007L 1000000009L) 1L) in
  Printf.printf "%Ld %Lx\n" x x;
  Printf.printf "%.17g %h %H %.1h %.20f\n" 0.1 1.5 (-0.1) 1.96875 0.1;
  Printf.printf "%.0f %.0f %.2f %.3e %g %g %f\n" 0.5 1.5 2.675 1e-310 1e21 123456789. 1e22;
  Printf.printf "%g %g %g %F\n" 0.0 (-0.0) (1.0 /. (-0.0)) (copysign 0.0 (-1.0))

let () =
  let n = ref 0 in
  let l = lazy (incr n; 42) in
  Printf.printf "%d %d %d\n" (Lazy.force l) (Lazy.force l) !n;
  let sq = Seq.take 5 (Seq.map (fun x -> x * x) (Seq.ints 1)) in
  print_endline (String.concat "," (List.of_seq (Seq.map string_of_int sq)))

let () =
  Scanf.sscanf "12 abc 3.5" "%d %s %f" (fun a b c -> Printf.printf "%d %s %g\n" a b c)

let () =
  let h = Hashtbl.create 8 in
  List.iter (fun w -> Hashtbl.replace h w (1 + try Hashtbl.find h w with Not_found -> 0))
    ["a"; "b"; "a"; "c"; "b"; "a"];
  let l = List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) h []) in
  List.iter (fun (k, v) -> Printf.printf "%s:%d " k v) l;
  print_newline ()

let () =
  match int_of_string_opt "12x", float_of_string_opt "1e3" with
  | None, Some f -> Printf.printf "ok %g\n" f
  | _ -> print_endline "bad"

let () = exit 3

(* a last line without a newline, then the end of the file *)
let () =
  let f = Filename.temp_file "lines" ".txt" in
  Out_channel.with_open_text f (fun oc -> output_string oc "a\nb\nc");
  List.iter print_endline (In_channel.with_open_text f In_channel.input_lines);
  Sys.remove f
