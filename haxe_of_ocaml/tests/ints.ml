(* Integer width: 63 bits on targets with 64-bit integers, 32 bits elsewhere (Sys.int_size).
   Everything printed is the same at either width. *)
let n = Sys.int_size
let check name b = Printf.printf "%s: %b\n" name b
let wide = n > 32

let () =
  check "max_int" (max_int = (1 lsl (n - 1)) - 1);
  check "min_int" (min_int = - max_int - 1 && min_int = 1 lsl (n - 1));
  check "add wraps" (max_int + 1 = min_int);
  check "mul wraps" (max_int * 3 = max_int - 2);
  check "neg min_int" (- min_int = min_int);
  check "div" (min_int / (-1) = min_int && min_int / 2 = - (1 lsl (n - 2)) && (-7) / 2 = -3);
  check "mod" ((-7) mod 2 = -1 && min_int mod (-1) = 0 && max_int mod 10 = (if wide then 3 else 7));
  check "lsr" (min_int lsr (n - 1) = 1 && (-1) lsr 1 = max_int);
  check "asr" (min_int asr (n - 1) = -1 && min_int asr 1 = min_int / 2);
  check "lsl" (1 lsl (n - 1) = min_int && 3 lsl (n - 1) = min_int);
  check "land/lor/lxor" (max_int land min_int = 0 && max_int lor min_int = -1 && max_int lxor (-1) = min_int);
  check "string_of_int" (string_of_int max_int
    = (if wide then "4611686018427387903" else "2147483647"));
  check "%x" (Printf.sprintf "%x" (-1) = (if wide then "7fffffffffffffff" else "ffffffff"));
  check "%u" (Printf.sprintf "%u" (-1) = (if wide then "9223372036854775807" else "4294967295"));
  check "%o" (Printf.sprintf "%o" min_int = (if wide then "400000000000000000000" else "20000000000"));
  check "int_of_string" (int_of_string (string_of_int max_int) = max_int
    && int_of_string (string_of_int min_int) = min_int
    && int_of_string "-0x1" = -1
    && int_of_string (if wide then "0x7fffffffffffffff" else "0xffffffff") = -1);
  check "int_of_string overflow"
    (int_of_string_opt (if wide then "4611686018427387904" else "2147483648") = None);
  check "float" (float_of_int max_int > 0. && int_of_float (float_of_int (1 lsl (n - 2))) = 1 lsl (n - 2));
  check "Int64" (Int64.to_int (Int64.of_int min_int) = min_int
    && Int64.of_int max_int = Int64.pred (Int64.shift_left 1L (n - 1))
    && Int64.to_int Int64.max_int = -1);
  check "Int32" (Int32.of_int min_int = (if wide then 0l else Int32.min_int) && Int32.of_int (-1) = -1l && Int32.to_int Int32.min_int = -0x8000_0000);
  check "compare" (compare min_int max_int < 0 && min_int < 0 && max_int > 0);
  check "Marshal" (let l = [min_int; max_int; 1 lsl 40 - 1 land max_int; -5] in
    Marshal.from_string (Marshal.to_string l []) 0 = l);
  Printf.printf "hash %d %d %d\n" (Hashtbl.hash 12345) (Hashtbl.hash (-3)) (Hashtbl.hash "ints");
  (* factorial modulo 2^int_size, then reduced to a 30-bit value *)
  let rec fact k = if k = 0 then 1 else k * fact (k - 1) in
  Printf.printf "fact 25 low bits %d\n" (fact 25 land 0x3fffffff)
