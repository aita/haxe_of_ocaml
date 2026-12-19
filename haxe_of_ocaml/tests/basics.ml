let () =
  Printf.printf "%d %5d|%-5d|%05d %x %X %o %+d\n" 42 42 42 42 255 255 8 7;
  Printf.printf "%s %S %c %C\n" "str" "quo\"ted" 'c' 'd';
  Printf.printf "%f %.3f %e %.2e %g %g %g\n" 3.14159 2.5 12345.678 0.000123 0.1 1e20 100.;
  Printf.printf "%b %B\n" true false;
  print_endline (string_of_float 1.0 ^ " " ^ string_of_float 0.1 ^ " " ^ string_of_float (1. /. 3.));
  print_endline (string_of_int (-17) ^ " " ^ string_of_int (17 / 5) ^ " " ^ string_of_int (-17 mod 5));
  Printf.printf "%d %d %d\n" (int_of_string "123") (int_of_string "0x1F") (int_of_string "-0b101");
  Printf.printf "%g %g\n" (float_of_string "2.5e3") (float_of_string "1_000.5");
  Printf.printf "%d %d %d\n" (max_int / 2 > 0 |> Bool.to_int) (abs (-5)) (compare "a" "b");
  let s = "Hello, World" in
  Printf.printf "%d %s %s %s\n" (String.length s) (String.sub s 0 5) (String.uppercase_ascii s) (String.lowercase_ascii s);
  Printf.printf "%s\n" (String.concat "|" (String.split_on_char ',' "a,b,,c"));
  Printf.printf "%d %b %b\n" (String.index s 'W') (String.contains s 'z') (String.starts_with ~prefix:"Hell" s);
  let b = Buffer.create 16 in
  for i = 1 to 5 do Buffer.add_string b (string_of_int i); Buffer.add_char b ' ' done;
  print_endline (Buffer.contents b);
  let by = Bytes.of_string "abcdef" in
  Bytes.set by 0 'X'; Bytes.fill by 1 2 '-';
  print_endline (Bytes.to_string by);
  print_endline (String.make 3 'z' ^ String.init 4 (fun i -> Char.chr (97 + i)));
  Printf.printf "%s\n" (String.map Char.uppercase_ascii "shout");
  Printf.printf "[%s]\n" (String.trim "  padded  ");
  Printf.printf "%.1f %.1f %.1f %.1f\n" (floor 2.7) (ceil 2.1) (Float.round 2.5) (sqrt 16.);
  Printf.printf "%d %d\n" (truncate 3.99) (int_of_float (-3.99));
  Printf.printf "%s\n" (Printf.sprintf "%3d|%-3s|%.2f" 7 "ab" 1.005);
  let x = ref 0 in
  while !x < 3 do incr x done;
  Printf.printf "%d\n" !x;
  for i = 3 downto 1 do print_int i done;
  print_newline ();
  Printf.printf "%s %s\n" (string_of_bool (1 < 2)) (if 2.5 > 1.5 then "yes" else "no");
  Printf.printf "%d\n" (List.fold_left ( + ) 0 [1; 2; 3; 4])

(* strings past ASCII: one byte a character, as literals and as cases *)
let () =
  let f s = match s with "caf\xe9" -> 1 | "abc" -> 2 | "x\xff" -> 3 | _ -> 0 in
  let s = "caf\xe9" in
  Printf.printf "%d %d %d %d %d %d\n" (String.length s) (Char.code s.[3])
    (f s) (f "abc") (f ("x" ^ String.make 1 (Char.chr 255))) (f "zz");
  Printf.printf "%F %F\n" (-. 0.0) (Float.copy_sign 0.0 (-1.0))
