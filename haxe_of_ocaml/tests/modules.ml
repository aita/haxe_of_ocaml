module type SHOW = sig type t val show : t -> string end
module Pair (A : SHOW) (B : SHOW) = struct
  type t = A.t * B.t
  let show (a, b) = "(" ^ A.show a ^ ", " ^ B.show b ^ ")"
end
module Int_show = struct type t = int let show = string_of_int end
module Str_show = struct type t = string let show s = "\"" ^ s ^ "\"" end
module P = Pair (Int_show) (Str_show)
let () = print_endline (P.show (1, "one"))

let show_all (type a) (module S : SHOW with type t = a) (l : a list) = String.concat ";" (List.map S.show l)
let () = print_endline (show_all (module Int_show) [1; 2; 3])

let greet ?(greeting = "Hello") ~name () = greeting ^ ", " ^ name
let () = print_endline (greet ~name:"Ann" ()); print_endline (greet ~greeting:"Hi" ~name:"Bob" ())

let counter () = let c = ref 0 in fun () -> incr c; !c
let c1 = counter () and c2 = counter ()
let () = ignore (c1 ()); ignore (c1 ()); Printf.printf "%d %d\n" (c1 ()) (c2 ())

let compose f g x = f (g x)
let add a b = a + b
let () = Printf.printf "%d %d\n" ((compose (add 1) (( * ) 2)) 5) (List.fold_left (fun f g -> compose f g) Fun.id [add 1; add 2] 10)

let rec fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)
let () = Printf.printf "%d\n" (fib 25)

module Counter : sig val next : unit -> int end = struct
  let n = ref 0
  let next () = incr n; !n
end
let () = ignore (Counter.next ()); Printf.printf "%d\n" (Counter.next ())

let () =
  let open List in
  Printf.printf "%d\n" (length (filter (fun x -> x mod 3 = 0) (init 30 Fun.id)))

let () = at_exit (fun () -> print_endline "at exit")
let () = print_string "no newline"; failwith "boom"
