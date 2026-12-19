(* Effects: deep and shallow handlers, reperform, unhandled effects, one-shot continuations *)

open Effect
open Effect.Deep

type _ Effect.t += Get : int Effect.t | Put : int -> unit Effect.t | Yield : unit Effect.t

let state (type b) (init : int) (f : unit -> b) : b =
  let s = ref init in
  try_with f ()
    { effc = fun (type a) (e : a Effect.t) : ((a, b) continuation -> b) option -> match e with
      | Get -> Some (fun (k : (a, _) continuation) -> continue k !s)
      | Put v -> Some (fun k -> s := v; continue k ())
      | _ -> None }

let () =
  state 10 (fun () ->
    let x = perform Get in
    perform (Put (x + 5));
    Printf.printf "%d\n" (perform Get))

(* generators via match_with, deep loops *)
let sum n =
  match_with (fun () -> for i = 1 to n do perform (Put i) done; 0) ()
    { retc = (fun x -> x);
      exnc = raise;
      effc = fun (type a) (e : a Effect.t) -> match e with
        | Put v -> Some (fun (k : (a, _) continuation) -> v + continue k ())
        | _ -> None }
let () = Printf.printf "%d\n" (sum 10000)

(* nested handlers, reperform, unhandled, exceptions *)
let () =
  let r = state 1 (fun () ->
    match_with (fun () -> perform Yield; perform Get + 100) ()
      { retc = (fun x -> x * 2); exnc = raise;
        effc = fun (type a) (e : a Effect.t) -> match e with
          | Yield -> Some (fun (k : (a, _) continuation) -> print_endline "yield"; continue k ())
          | _ -> None }) in
  Printf.printf "%d\n" r;
  (try perform Yield with Unhandled _ -> print_endline "unhandled");
  (try state 0 (fun () -> perform Yield) with Unhandled _ -> print_endline "unhandled inside");
  let k' = ref None in
  (try
    try_with (fun () -> perform Yield; failwith "boom") ()
      { effc = fun (type a) (e : a Effect.t) -> match e with
        | Yield -> Some (fun (k : (a, _) continuation) -> k' := Some (Obj.magic k); continue k ())
        | _ -> None }
  with Failure m -> print_endline m);
  (match !k' with
   | Some k -> (try continue (k : (unit, unit) continuation) () with Continuation_already_resumed -> print_endline "already")
   | None -> ());
  let r = match_with (fun () -> perform Yield; 1) ()
    { retc = Fun.id; exnc = (fun e -> print_endline (Printexc.to_string e); -1);
      effc = fun (type a) (e : a Effect.t) -> match e with
        | Yield -> Some (fun (k : (a, _) continuation) -> discontinue k Exit)
        | _ -> None } in
  Printf.printf "%d\n" r

(* shallow handlers: a generator *)
let () =
  let open Effect.Shallow in
  let gen = fiber (fun () -> for i = 1 to 3 do perform (Put i) done) in
  let rec loop : type a. (a, unit) continuation -> a -> unit = fun k v ->
    continue_with k v
      { retc = (fun () -> print_endline "done"); exnc = raise;
        effc = fun (type b) (e : b Effect.t) -> match e with
          | Put i -> Some (fun (k : (b, unit) continuation) -> Printf.printf "got %d\n" i; loop k ())
          | _ -> None } in
  loop gen ()

(* a try in the computation is back in place when it resumes; the handler's own is not in it *)
let () =
  let r = state 0 (fun () ->
    try
      try perform (Put 7); failwith "inner" with Failure m -> print_endline m; perform Get
    with Not_found -> -1) in
  Printf.printf "%d\n" r;
  match state 0 (fun () -> try perform (Put 1); raise Not_found with Exit -> ()) with
  | () -> ()
  | exception Not_found -> print_endline "through the handler"

(* a million suspensions, and a generator over a deep recursion *)
let () =
  let n = ref 0 in
  try_with (fun () -> for _ = 1 to 1_000_000 do perform Yield done) ()
    { effc = fun (type a) (e : a Effect.t) -> match e with
      | Yield -> Some (fun (k : (a, _) continuation) -> incr n; continue k ())
      | _ -> None };
  Printf.printf "%d\n" !n;
  let rec walk d = if d > 0 then (perform (Put d); walk (d - 1); perform (Put (-d))) in
  let s = ref 0 in
  try_with walk 100_000
    { effc = fun (type a) (e : a Effect.t) -> match e with
      | Put v -> Some (fun (k : (a, _) continuation) -> s := !s + (if v > 0 then 1 else 2); continue k ())
      | _ -> None };
  Printf.printf "%d\n" !s
