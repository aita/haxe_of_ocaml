(* recursion deeper than any target's stack *)
let rec sum n = if n = 0 then 0 else n mod 7 + sum (n - 1)
let () = Printf.printf "sum %d\n" (sum 1_000_000)

let rec even n = n = 0 || odd (n - 1)
and odd n = n <> 0 && even (n - 1)
let () = Printf.printf "even %b\n" (even 1_000_001)

(* a list built without tail calls, and walked without them *)
let rec build n = if n = 0 then [] else n :: build (n - 1)
let rec len = function [] -> 0 | _ :: r -> 1 + len r
let l = build 1_000_000
let () = Printf.printf "len %d\n" (len l)
let () = Printf.printf "map %d\n" (List.length (List.map (fun x -> x + 1) l))
let rec append a b = match a with [] -> b | x :: r -> x :: append r b
let () = Printf.printf "append %d\n" (len (append l l))

(* an exception raised deep down, handled at the top and half way *)
exception Found of int
let rec find n = if n = 0 then raise (Found 42) else 1 + find (n - 1)
let () = Printf.printf "found %d\n" (try find 500_000 with Found k -> k)
let rec guarded n =
  if n = 0 then raise Not_found
  else if n = 250_000 then (try guarded (n - 1) with Not_found -> -n)
  else 1 + guarded (n - 1)
let () = Printf.printf "guarded %d\n" (guarded 500_000)

(* deep recursion in a function given to a higher-order one *)
let rec tree n = if n = 0 then `Leaf else `Node (tree (n - 1), n)
let rec depth = function `Leaf -> 0 | `Node (t, _) -> 1 + depth t
let () = Printf.printf "depth %d\n" (depth (tree 300_000))
let () = Printf.printf "fold %d\n" (List.fold_right (fun x acc -> x + acc) (List.init 300_000 (fun i -> i mod 10)) 0)
