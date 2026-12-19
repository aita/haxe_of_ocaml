(* Regressions found by running OCaml's own testsuite *)

let pf x = Printf.printf "%h %.17g\n" x x

(* evaluation order: a variable argument must be read before an impure one to its left changes it *)
let () =
  let r = ref 0 in
  let f a b = a * 10 + b in
  let x = !r in
  print_int (f (r := 5; !r) x); print_newline ();
  for i = (print_string "lo "; 0) to (print_string "hi "; 2) do print_int i done;
  print_newline ()

(* constant data containing int64 *)
let l64 = [1L; -1L; Int64.max_int; Int64.min_int]
let () = List.iter (fun v -> print_endline (Int64.to_string v)) l64

(* hex floats, frexp, ldexp, round, fma *)
let () =
  List.iter (fun s -> pf (float_of_string s))
    ["0x1p-1074"; "0x1.fffffffffffffp1023"; "-0x1.8p1"; "0x.8p1"; "0x1p-1075"];
  let m, e = frexp 1e-310 in pf m; print_int e; print_newline ();
  pf (ldexp 0.75 (-1073));
  List.iter (fun x -> pf (Float.round x)) [0.5; -0.5; 2.5; 0.49999999999999994];
  pf (Float.fma 0.1 10. (-1.));
  pf (Float.fma 1e308 10. (-1e308 *. 10.))

(* -0.0 vs 0.0 and empty float arrays *)
let () =
  Printf.printf "%b %b %b\n" (compare 0.0 (-0.0) = 0) (Float.equal 0.0 (-0.0)) (1. /. (-0.0) < 0.);
  let e = Array.make 0 1.0 in
  Printf.printf "%d %d\n" (Array.length e) (Array.length (Array.append e [||]));
  let fa = Float.Array.make 3 2.5 in
  Printf.printf "%g\n" (Float.Array.fold_left (+.) 0. fa)

(* Int64.of_string range checks *)
let () =
  List.iter (fun s ->
    print_endline (match Int64.of_string_opt s with Some v -> Int64.to_string v | None -> "None"))
    ["9223372036854775807"; "9223372036854775808"; "-9223372036854775808"; "-9223372036854775809";
     "0xFFFFFFFFFFFFFFFF"; "0x10000000000000000"; "0u18446744073709551615"; "0u18446744073709551616";
     String.make 100 '9'; "0b1_0"]

(* Obj.new_block validation *)
let () =
  List.iter (fun (t, n) ->
    print_endline (match Obj.new_block t n with _ -> "ok" | exception Invalid_argument _ -> "invalid"))
    [(0, 2); (255, 1); (252, 0)]

(* structural compare on deep and mixed data *)
let () =
  let rec deep n acc = if n = 0 then acc else deep (n - 1) (n :: acc) in
  let a = deep 200000 [] and b = deep 200000 [] in
  Printf.printf "%d %b\n" (compare a b) (a = b);
  Printf.printf "%d %d\n" (compare (Some [|1.;2.|]) (Some [|1.;3.|])) (compare ("a", 2L) ("a", 1L))

(* bigarrays through Marshal *)
let () =
  let open Bigarray in
  let a = Array1.init float64 c_layout 4 float_of_int in
  let b : (float, float64_elt, c_layout) Array1.t = Marshal.from_string (Marshal.to_string a []) 0 in
  for i = 0 to 3 do Printf.printf "%g " b.{i} done;
  print_newline ()
