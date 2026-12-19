(* Runtime primitives beyond the core: Bigarray, Marshal, files, Digest, Weak/Ephemeron,
   objects, float math, binary loads and stores. *)
let pr = print_endline
let pf = Printf.printf

let () =
  let open Bigarray in
  let a = Array1.create float64 c_layout 5 in
  Array1.fill a 1.5;
  a.{2} <- 3.25;
  pf "ba1 %d %g %g\n" (Array1.dim a) a.{0} a.{2};
  let m = Array2.init int32 fortran_layout 2 3 (fun i j -> Int32.of_int (i * 10 + j)) in
  pf "ba2 %d %d %ld %ld\n" (Array2.dim1 m) (Array2.dim2 m) m.{1,1} m.{2,3};
  let b = Array1.of_array int8_unsigned c_layout [| 1; 255; 300; -1 |] in
  pf "u8 %d %d %d %d\n" b.{0} b.{1} b.{2} b.{3};
  let s = Array1.of_array int16_signed c_layout [| 40000; -3 |] in
  pf "s16 %d %d\n" s.{0} s.{1};
  let f32 = Array1.of_array float32 c_layout [| 0.1 |] in
  pf "f32 %.10f\n" f32.{0};
  let sub = Array1.sub (Array1.of_array int c_layout [| 0; 1; 2; 3; 4; 5 |]) 2 3 in
  pf "sub %d %d\n" (Array1.dim sub) sub.{0};
  let g = Genarray.create complex64 c_layout [| 2; 2 |] in
  Genarray.set g [| 1; 0 |] { Complex.re = 1.; im = -2. };
  let c = Genarray.get g [| 1; 0 |] in
  pf "cx %g %g %d\n" c.Complex.re c.Complex.im (Genarray.num_dims g);
  let r = reshape_1 g 4 in
  pf "reshape %g\n" (r.{2}).Complex.im;
  let sl = Array2.slice_left (Array2.init int c_layout 3 4 (fun i j -> i * 4 + j)) 2 in
  pf "slice %d %d\n" (Array1.dim sl) sl.{3};
  let dst = Array1.create int c_layout 3 in
  Array1.blit (Array1.of_array int c_layout [| 7; 8; 9 |]) dst;
  pf "blit %d\n" dst.{2}

type t = Leaf | Node of t * string * float * t

let () =
  let v = (Node (Leaf, "abc", 2.5, Node (Leaf, "", -0.0, Leaf)), [1; 2; 3], [| 1.0; 2.0 |], 0x7fff_ffffL, Some 'x') in
  let s = Marshal.to_string v [] in
  pf "marshal %d %s\n" (String.length s) (Digest.to_hex (Digest.string s));
  let (t, l, a, i, o) : t * int list * float array * int64 * char option = Marshal.from_string s 0 in
  (match t with Node (_, str, f, Node (_, _, g, _)) -> pf "%s %g %g\n" str f (1. /. g) | _ -> ());
  pf "%d %g %Ld %c\n" (List.fold_left (+) 0 l) a.(1) i (Option.get o);
  let shared = let x = ref 7 in (x, x) in
  let s2 = Marshal.to_string shared [] in
  let (p, q) : int ref * int ref = Marshal.from_string s2 0 in
  pf "shared %d %b %d\n" (String.length s2) (p == q) (Marshal.total_size (Bytes.of_string s2) 0);
  let big = List.init 300 (fun i -> string_of_int i) in
  let s3 = Marshal.to_string big [Marshal.No_sharing] in
  pf "big %d %s\n" (String.length s3) (Digest.to_hex (Digest.string s3));
  (try ignore (Marshal.to_string (fun x -> x + 1) []) with Invalid_argument m -> pr m)

let () =
  let fn = "prims_test.tmp" in
  let oc = open_out fn in
  output_string oc "hello\nworld\n";
  Printf.fprintf oc "%d\n" 42;
  pf "pos %d\n" (pos_out oc);
  close_out oc;
  let oc = open_out_gen [Open_append] 0o644 fn in
  output_string oc "tail\n"; close_out oc;
  let ic = open_in fn in
  pf "len %d\n" (in_channel_length ic);
  let l1 = input_line ic in
  seek_in ic 6;
  let l2 = input_line ic in
  pf "%s %s %d\n" l1 l2 (pos_in ic);
  let rest = really_input_string ic (in_channel_length ic - pos_in ic) in
  pf "rest %S\n" rest;
  close_in ic;
  let oc = open_out_bin fn in
  output_value oc [1; 2; 3]; output_binary_int oc 258; close_out oc;
  let ic = open_in_bin fn in
  let l : int list = input_value ic in
  pf "value %d %d\n" (List.length l) (input_binary_int ic);
  close_in ic;
  pf "exists %b %b\n" (Sys.file_exists fn) (Sys.is_directory ".");
  Sys.rename fn (fn ^ "2");
  pf "renamed %b %b\n" (Sys.file_exists fn) (Sys.file_exists (fn ^ "2"));
  Sys.remove (fn ^ "2");
  pf "removed %b\n" (Sys.file_exists (fn ^ "2"));
  (try ignore (open_in "no/such/file") with Sys_error _ -> pr "sys_error");
  let d = "prims_test_dir" in
  Sys.mkdir d 0o755;
  close_out (open_out (Filename.concat d "a"));
  pf "dir %s\n" (String.concat "," (Array.to_list (Sys.readdir d)));
  Sys.remove (Filename.concat d "a"); Sys.rmdir d;
  pf "gone %b\n" (Sys.file_exists d)

let () =
  pr (Digest.to_hex (Digest.string "The quick brown fox"));
  pr (Digest.to_hex (Digest.bytes (Bytes.make 200 'z')));
  let rs = Random.State.make [| 1; 2; 3 |] in
  pf "random %d %d %g\n" (Random.State.int rs 1000) (Random.State.bits rs) (Random.State.float rs 1.)

let () =
  let w = Weak.create 3 in
  Weak.set w 1 (Some "k");
  pf "weak %b %b %d\n" (Weak.check w 0) (Weak.check w 1) (Weak.length w);
  let module H = Hashtbl.Make (struct type t = string let equal = (=) let hash = Hashtbl.hash end) in
  let module E = Ephemeron.K1.Make (struct type t = string let equal = (=) let hash = Hashtbl.hash end) in
  ignore (H.create 1);
  let e = E.create 4 in
  E.replace e "a" 1; E.replace e "b" 2;
  pf "ephe %d %d\n" (E.find e "b") (E.length e)

class counter init = object (self)
  val mutable n = init
  method get = n
  method incr = n <- n + 1; self
  method add k = for _ = 1 to k do ignore self#incr done
end

class virtual shape = object (self)
  method virtual area : float
  method describe = Printf.sprintf "area %.2f" self#area
end
class square s = object inherit shape method area = s *. s end
class circle r = object inherit shape method area = 3.14159 *. r *. r end

let () =
  let c = new counter 3 in
  c#add 4;
  pf "obj %d\n" (c#incr#get);
  List.iter (fun (s : shape) -> pr s#describe) [ (new square 2. :> shape); (new circle 1. :> shape) ];
  let o = object method x = 1 method y = "y" end in
  pf "imm %d %s\n" o#x o#y;
  let c2 = Oo.copy c in
  ignore c2#incr;
  pf "copy %d %d\n" c#get c2#get

let () =
  pf "%.6f %.6f %.6f %.6f\n" (Float.erf 0.5) (Float.erfc 0.5) (Float.cbrt 27.) (Float.exp2 10.);
  pf "%.6f %.6f %.6f\n" (Float.acosh 2.) (Float.asinh 1.) (Float.atanh 0.5);
  pf "%h\n" (Float.fma 0.1 10. (-1.));
  let b = Bytes.make 8 '\000' in
  Bytes.set_int16_le b 0 (-2); Bytes.set_int32_be b 2 0x01020304l;
  pf "%d %d %ld %d\n" (Bytes.get_int16_le b 0) (Bytes.get_uint16_be b 0) (Bytes.get_int32_le b 2) (Bytes.get_uint8 b 5);
  Bytes.set_int64_le b 0 0x0102030405060708L;
  pf "%Lx %Lx\n" (Bytes.get_int64_le b 0) (Bytes.get_int64_be b 0);
  pf "%x %lx %Lx\n" (Bytes.get_uint16_be (Bytes.of_string "\x12\x34") 0) (Int32.of_int 5) (String.get_int64_be "abcdefgh" 0)
