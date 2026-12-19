(* Minimal JSON reader for .hxir files (the json library only writes). *)
open Json

exception Parse_error of int * string

let parse (s : string) : Json.t =
	let len = String.length s in
	let i = ref 0 in
	let fail msg = raise (Parse_error (!i,msg)) in
	let rec ws () = if !i < len && (match s.[!i] with ' ' | '\t' | '\n' | '\r' -> true | _ -> false) then (incr i; ws ()) in
	let expect c = ws (); if !i < len && s.[!i] = c then incr i else fail (Printf.sprintf "expected '%c'" c) in
	let lit word v = if !i + String.length word <= len && String.sub s !i (String.length word) = word then (i := !i + String.length word; v) else fail "bad literal" in
	let str () =
		expect '"';
		let b = Buffer.create 16 in
		let rec loop () =
			if !i >= len then fail "unterminated string";
			let c = s.[!i] in
			incr i;
			match c with
			| '"' -> ()
			| '\\' ->
				let e = s.[!i] in
				incr i;
				(match e with
				| 'n' -> Buffer.add_char b '\n'
				| 't' -> Buffer.add_char b '\t'
				| 'r' -> Buffer.add_char b '\r'
				| 'b' -> Buffer.add_char b '\b'
				| 'f' -> Buffer.add_char b '\012'
				| 'u' ->
					let code = int_of_string ("0x" ^ String.sub s !i 4) in
					i := !i + 4;
					Buffer.add_utf_8_uchar b (Uchar.of_int code)
				| c -> Buffer.add_char b c);
				loop ()
			| c -> Buffer.add_char b c; loop ()
		in
		loop ();
		Buffer.contents b
	in
	let rec value () =
		ws ();
		if !i >= len then fail "unexpected end";
		match s.[!i] with
		| '{' ->
			incr i; ws ();
			if s.[!i] = '}' then (incr i; JObject []) else
			let rec fields acc =
				let k = str () in
				expect ':';
				let v = value () in
				ws ();
				if s.[!i] = ',' then (incr i; fields ((k,v) :: acc)) else (expect '}'; JObject (List.rev ((k,v) :: acc)))
			in
			fields []
		| '[' ->
			incr i; ws ();
			if s.[!i] = ']' then (incr i; JArray []) else
			let rec items acc =
				let v = value () in
				ws ();
				if s.[!i] = ',' then (incr i; items (v :: acc)) else (expect ']'; JArray (List.rev (v :: acc)))
			in
			items []
		| '"' -> JString (str ())
		| 't' -> lit "true" (JBool true)
		| 'f' -> lit "false" (JBool false)
		| 'n' -> lit "null" JNull
		| _ ->
			let start = !i in
			while !i < len && (match s.[!i] with '0'..'9' | '-' | '+' | '.' | 'e' | 'E' -> true | _ -> false) do incr i done;
			let n = String.sub s start (!i - start) in
			(match int_of_string_opt n with Some v -> JInt v | None -> (try JFloat (float_of_string n) with _ -> fail "bad number"))
	in
	let v = value () in
	ws ();
	if !i <> len then fail "trailing input";
	v
