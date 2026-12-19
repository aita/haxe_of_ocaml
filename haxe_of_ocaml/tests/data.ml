type shape = Circle of float | Rect of float * float | Empty
let area = function Circle r -> 3.0 *. r *. r | Rect (w, h) -> w *. h | Empty -> 0.
let () = Printf.printf "%g\n" (List.fold_left (fun a s -> a +. area s) 0. [Circle 1.; Rect (2., 3.); Empty])

type 'a tree = Leaf | Node of 'a tree * 'a * 'a tree
let rec insert x = function
  | Leaf -> Node (Leaf, x, Leaf)
  | Node (l, y, r) as t -> if x < y then Node (insert x l, y, r) else if x > y then Node (l, y, insert x r) else t
let rec to_list = function Leaf -> [] | Node (l, x, r) -> to_list l @ [x] @ to_list r
let () = print_endline (String.concat " " (List.map string_of_int (to_list (List.fold_right insert [5; 3; 8; 1; 4; 7; 9; 3] Leaf))))

type person = { name : string; mutable age : int }
let p = { name = "Ann"; age = 30 }
let () = p.age <- p.age + 1; Printf.printf "%s %d\n" p.name p.age
let q = { p with name = "Bob" }
let () = Printf.printf "%s %d %b\n" q.name q.age (p = q)

let classify = function
  | n when n < 0 -> "negative"
  | 0 -> "zero"
  | n when n mod 2 = 0 -> "even"
  | _ -> "odd"
let () = print_endline (String.concat "," (List.map classify [-3; 0; 4; 7]))

let poly = function `A -> "a" | `B n -> "b" ^ string_of_int n | `C (x, y) -> x ^ y
let () = print_endline (poly `A ^ poly (`B 3) ^ poly (`C ("x", "y")))

exception E of string * int
let () =
  (try raise (E ("boom", 3)) with E (s, n) -> Printf.printf "caught %s %d\n" s n);
  (match List.assoc 5 [(1, "a")] with exception Not_found -> print_endline "no 5" | s -> print_endline s);
  (try ignore (List.nth [1] 5) with Failure m | Invalid_argument m -> print_endline m);
  Printf.printf "%s\n" (Printexc.to_string (E ("x", 1)))

let () =
  let h = Hashtbl.create 16 in
  List.iter (fun (k, v) -> Hashtbl.replace h k v) [("one", 1); ("two", 2); ("three", 3); ("four", 4); ("five", 5)];
  Hashtbl.iter (fun k v -> Printf.printf "%s=%d " k v) h;
  print_newline ();
  Printf.printf "%d %d %d\n" (Hashtbl.hash "hello") (Hashtbl.hash 42) (Hashtbl.hash (1, "a", [2]));
  let h2 = Hashtbl.create 4 in
  for i = 1 to 20 do Hashtbl.add h2 (i * 7) i done;
  Hashtbl.iter (fun k v -> Printf.printf "%d:%d " k v) h2;
  print_newline ()

module SMap = Map.Make (String)
module ISet = Set.Make (Int)
let () =
  let m = List.fold_left (fun m (k, v) -> SMap.add k v m) SMap.empty [("b", 2); ("a", 1); ("c", 3)] in
  SMap.iter (fun k v -> Printf.printf "%s:%d " k v) m;
  Printf.printf "| %d\n" (SMap.find "b" m);
  let s = ISet.of_list [5; 1; 4; 1; 3] in
  Printf.printf "%s %b\n" (String.concat "," (List.map string_of_int (ISet.elements s))) (ISet.mem 4 s)

let () =
  let st = Stack.create () and qu = Queue.create () in
  List.iter (fun x -> Stack.push x st; Queue.add x qu) [1; 2; 3];
  Printf.printf "%d %d\n" (Stack.pop st) (Queue.pop qu);
  let lz = lazy (print_endline "forced"; 10) in
  Printf.printf "%d %d\n" (Lazy.force lz) (Lazy.force lz);
  let o = Some 3 in
  Printf.printf "%d %d\n" (Option.value ~default:0 o) (Option.value ~default:0 None)

let () =
  let a = Array.init 6 (fun i -> (i * 37) mod 11) in
  Array.sort compare a;
  print_endline (String.concat " " (Array.to_list (Array.map string_of_int a)));
  let l = List.sort (fun a b -> compare b a) [3; 1; 4; 1; 5; 9; 2; 6] in
  print_endline (String.concat " " (List.map string_of_int l));
  Printf.printf "%b %b\n" (List.mem 4 l) (List.exists (fun x -> x > 8) l)
