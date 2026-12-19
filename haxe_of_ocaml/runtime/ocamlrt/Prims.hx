package ocamlrt;

import firrt.Fir;
import firrt.OInt;
import firrt.Fir.Clo;

/** A channel: a descriptor, and the bytes not yet written or not yet read. **/
class Chan {
	static var count = 0;

	/** for compare: channels compare as their creation order **/
	public final id = count++;

	public var fd:Int;
	public var out:StringBuf;
	public var input:String;
	public var pos:Int;
	public var name:String = "";
	/** where in the file the bytes not yet written go **/
	public var offset:Int = 0;
	public var buffered = true;
	public var closed = false;
	public var binary = true;

	public function new(fd:Int) {
		this.fd = fd;
		out = new StringBuf();
		pos = 0;
	}
}

/**
	OCaml's external primitives (the C functions of its runtime) for programs compiled by
	ocaml2hxir: static functions named as they are in OCaml. Values are Fir's (firrt.Fir): ints are
	32 bits, strings hold one character per byte, bytes are haxe.io.Bytes, blocks are arrays with
	the tag first.
**/
class Prims {
	// exceptions

	static var predefs:Map<String, Dynamic> = new Map();
	static var nextOid = 0;

	static final predefNames = [
		"Out_of_memory", "Sys_error", "Failure", "Invalid_argument", "End_of_file", "Division_by_zero", "Not_found", "Match_failure",
		"Stack_overflow", "Sys_blocked_io", "Assert_failure", "Undefined_recursive_module"
	];

	public static function caml_predef(name:String):Dynamic {
		var e = predefs.get(name);
		if (e == null) {
			e = [248, name, -1 - predefNames.indexOf(name)];
			predefs.set(name, e);
		}
		return e;
	}

	static function raise(name:String, ?arg:Dynamic):Dynamic {
		var e = caml_predef(name);
		throw(arg == null ? e : [0, e, arg] : Dynamic);
	}

	public static function failwith(s:String):Dynamic
		return raise("Failure", s);

	public static function invalidArg(s:String):Dynamic
		return raise("Invalid_argument", s);

	public static function caml_fresh_oo_id(_:Dynamic):OInt
		return ++nextOid;

	public static function caml_set_oo_id(b:Dynamic):Dynamic {
		(b : Array<Dynamic>)[2] = ++nextOid;
		return b;
	}

	/** whether a value is in the shared (major) heap: all are here **/
	public static function caml_obj_is_shared(_:Dynamic):OInt
		return 1;

	public static function caml_missing(name:String, _:Dynamic):Dynamic
		return failwith("primitive " + name + " is not available");

	public static function caml_int_size(_:Dynamic):OInt
		return Fir.INT_BITS;

	/** an int past 32 bits, from its halves **/
	public static function caml_int_const(hi:Int, lo:Int):OInt
		return Fir.ofHalves(hi, lo);

	public static function caml_div(a:OInt, b:OInt):OInt {
		if (b == 0)
			raise("Division_by_zero");
		return Fir.divu(a, b);
	}

	public static function caml_mod(a:OInt, b:OInt):OInt {
		if (b == 0)
			raise("Division_by_zero");
		return Fir.modu(a, b);
	}

	public static var named(default, null):Map<String, Dynamic> = new Map();

	public static function caml_register_named_value(name:String, v:Dynamic):OInt {
		named.set(name, v);
		return 0;
	}

	/** An exception nothing handles: the program ends as OCaml's does. **/
	public static function fatal(e:Dynamic):Void {
		if (!Std.isOfType(e, Array))
			throw e;
		// Printexc.set_uncaught_exception_handler's: it runs at_exit itself
		var handler = named.get("Printexc.handle_uncaught_exception");
		if (handler != null) {
			Fir.call(handler, [e, 0]);
			flushAll();
			exit(2);
		}
		var atExit = named.get("Pervasives.do_at_exit");
		if (atExit != null)
			try
				Fir.call(atExit, [0])
			catch (_:Dynamic) {}
		flushAll();
		write(2, "Fatal error: exception " + formatException(e) + "\n");
		exit(2);
	}

	/** The runtime's own fatal error: the program ends there, without at_exit. **/
	public static function fatalError(msg:String):Dynamic {
		write(2, "Fatal error: " + msg + "\n");
		exit(2);
		return null;
	}

	static function formatException(e:Array<Dynamic>):String {
		if (e[0] != 0)
			return e[1];
		var id:Array<Dynamic> = e[1];
		var buf = new StringBuf();
		buf.add(id[1]);
		var bucket = e, start = 2;
		var special = ["Match_failure", "Assert_failure", "Undefined_recursive_module"].indexOf(id[1]) >= 0;
		if (e.length == 3 && special && Std.isOfType(e[2], Array) && (e[2] : Array<Dynamic>)[0] == 0) {
			bucket = e[2];
			start = 1;
		}
		buf.add("(");
		for (i in start...bucket.length) {
			if (i > start)
				buf.add(", ");
			var v:Dynamic = bucket[i];
			if (Std.isOfType(v, String))
				buf.add('"' + v + '"');
			else if (Fir.isInteger(v))
				buf.add(Std.string(v));
			else
				buf.add("_");
		}
		buf.add(")");
		return buf.toString();
	}

	// comparison

	static function isBlock(v:Dynamic):Bool
		return Std.isOfType(v, Array);

	/** compare's tag of a value that is not an int **/
	static function tagOf(v:Dynamic):Int {
		if (Std.isOfType(v, Array))
			return (v : Array<Dynamic>)[0];
		if (Std.isOfType(v, String) || Std.isOfType(v, haxe.io.Bytes))
			return 252;
		if (Std.isOfType(v, Clo))
			return 247;
		if (isInt64(v))
			return 255;
		return 253;
	}

	/** compares the blocks' fields with a stack of its own, as compare.c does: lists are long **/
	public static function cmp(a:Dynamic, b:Dynamic, total:Bool):Int {
		var xs:Array<Array<Dynamic>> = [], ys:Array<Array<Dynamic>> = [], is:Array<Int> = [];
		while (true) {
			var c = cmpShallow(a, b, total);
			if (c != 0)
				return c;
			if (isBlock(a) && (a : Array<Dynamic>).length > 1 && (a : Array<Dynamic>)[0] != 248 && !Fir.same(a, b)) {
				xs.push(a);
				ys.push(b);
				is.push(1);
			}
			// the next pair of fields
			while (xs.length > 0 && is[is.length - 1] >= xs[xs.length - 1].length) {
				xs.pop();
				ys.pop();
				is.pop();
			}
			if (xs.length == 0)
				return 0;
			var i = is[is.length - 1]++;
			a = xs[xs.length - 1][i];
			b = ys[ys.length - 1][i];
		}
	}

	/** a and b compared but for their fields, which compare as equal **/
	static function cmpShallow(a:Dynamic, b:Dynamic, total:Bool):Int {
		// = goes into a block even if it is the same, as compare.c: a function in it raises
		if (Fir.same(a, b) && !Std.isOfType(a, Float) && (total || !(isBlock(a) || Std.isOfType(a, Clo))))
			return 0;
		if (Std.isOfType(a, String) && Std.isOfType(b, String))
			return strcmp(a, b);
		if (Std.isOfType(a, haxe.io.Bytes) && Std.isOfType(b, haxe.io.Bytes))
			return (a : haxe.io.Bytes).compare(b) < 0 ? -1 : ((a : haxe.io.Bytes).compare(b) > 0 ? 1 : 0);
		if (isInt64(a) && isInt64(b))
			return haxe.Int64.compare(i64(a), i64(b)) < 0 ? -1 : (haxe.Int64.compare(i64(a), i64(b)) > 0 ? 1 : 0);
		#if (hl || jvm || cpp)
		if (Fir.isInteger(a) && Fir.isInteger(b))
			return (a : OInt) < (b : OInt) ? -1 : ((a : OInt) > (b : OInt) ? 1 : 0);
		#end
		if (Std.isOfType(a, Clo) || Std.isOfType(b, Clo)) {
			// a closure compares with what is not one, by tags (an int is below any block)
			if (Std.isOfType(a, Clo) && Std.isOfType(b, Clo))
				return invalidArg("compare: functional value");
			if (Fir.isInteger(a))
				return -1;
			if (Fir.isInteger(b))
				return 1;
			return tagOf(a) < tagOf(b) ? -1 : 1;
		}
		// custom blocks: channels, bigarrays (compared by contents, as bigarray.c does)
		if (Std.isOfType(a, Chan) && Std.isOfType(b, Chan))
			return (a : Chan).id < (b : Chan).id ? -1 : 1;
		if (Std.isOfType(a, Ba) && Std.isOfType(b, Ba))
			return Ba.compare(a, b, total);
		var ba = isBlock(a), bb = isBlock(b);
		if (!ba && !bb) {
			var x:Float = a, y:Float = b;
			if (x < y)
				return -1;
			if (x > y)
				return 1;
			if (x == y)
				return 0;
			// a nan: for compare, equal to itself and below anything else; for =, unordered
			if (!total)
				return 2;
			return x != x ? (y != y ? 0 : -1) : 1;
		}
		if (!ba)
			return -1;
		if (!bb)
			return 1;
		var x:Array<Dynamic> = a, y:Array<Dynamic> = b;
		// a float array may have tag 0 where an integral float reads as an int (JS): the same type
		if (x[0] != y[0] && !(x[0] + y[0] == 254 && (x[0] == 0 || y[0] == 0)))
			return x[0] < y[0] ? -1 : 1;
		if (x[0] == 248)
			return x[2] < y[2] ? -1 : (x[2] > y[2] ? 1 : 0);
		if (x[0] == 245)
			return invalidArg("compare: continuation value");
		if (x.length != y.length)
			return x.length < y.length ? -1 : 1;
		return 0;
	}

	public static function caml_compare(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, true);

	public static function caml_equal(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, false) == 0 ? 1 : 0;

	public static function caml_notequal(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, false) != 0 ? 1 : 0;

	public static function caml_lessthan(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, false) == -1 ? 1 : 0;

	public static function caml_lessequal(a:Dynamic, b:Dynamic):OInt {
		var c = cmp(a, b, false);
		return c == -1 || c == 0 ? 1 : 0;
	}

	public static function caml_greaterthan(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, false) == 1 ? 1 : 0;

	public static function caml_greaterequal(a:Dynamic, b:Dynamic):OInt {
		var c = cmp(a, b, false);
		return c == 1 || c == 0 ? 1 : 0;
	}

	public static function caml_int_compare(a:OInt, b:OInt):OInt
		return a < b ? -1 : (a > b ? 1 : 0);

	public static function caml_float_compare(a:Float, b:Float):OInt
		return Fir.compareFloat(a, b);

	static function strcmp(a:String, b:String):Int {
		var n = a.length < b.length ? a.length : b.length;
		for (i in 0...n) {
			var x = StringTools.fastCodeAt(a, i), y = StringTools.fastCodeAt(b, i);
			if (x != y)
				return x < y ? -1 : 1;
		}
		return a.length < b.length ? -1 : (a.length > b.length ? 1 : 0);
	}

	public static function caml_string_compare(a:String, b:String):OInt
		return strcmp(a, b);

	public static function caml_string_equal(a:String, b:String):OInt
		return a == b ? 1 : 0;

	public static function caml_string_notequal(a:String, b:String):OInt
		return a != b ? 1 : 0;

	public static function caml_string_lessthan(a:String, b:String):OInt
		return strcmp(a, b) < 0 ? 1 : 0;

	public static function caml_string_lessequal(a:String, b:String):OInt
		return strcmp(a, b) <= 0 ? 1 : 0;

	public static function caml_string_greaterthan(a:String, b:String):OInt
		return strcmp(a, b) > 0 ? 1 : 0;

	public static function caml_string_greaterequal(a:String, b:String):OInt
		return strcmp(a, b) >= 0 ? 1 : 0;

	public static function caml_bytes_compare(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, true);

	public static function caml_bytes_equal(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, true) == 0 ? 1 : 0;

	public static function caml_bytes_notequal(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, true) != 0 ? 1 : 0;

	public static function caml_bytes_lessthan(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, true) < 0 ? 1 : 0;

	public static function caml_bytes_lessequal(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, true) <= 0 ? 1 : 0;

	public static function caml_bytes_greaterthan(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, true) > 0 ? 1 : 0;

	public static function caml_bytes_greaterequal(a:Dynamic, b:Dynamic):OInt
		return cmp(a, b, true) >= 0 ? 1 : 0;

	// hashing, as OCaml's runtime does (hash.c), so tables are in the same order

	static inline function mul32(a:Int, b:Int):Int
		return Fir.mul32(a, b);

	static inline function rotl(x:Int, n:Int):Int
		return Fir.lsl32(x, n) | (x >>> (32 - n));

	static function mix(h:Int, d:Int):Int {
		d = mul32(d, 0xcc9e2d51);
		d = rotl(d, 15);
		d = mul32(d, 0x1b873593);
		h = h ^ d;
		h = rotl(h, 13);
		return Fir.add32(mul32(h, 5), 0xe6546b64);
	}

	static function finalMix(h:Int):Int {
		h = h ^ (h >>> 16);
		h = mul32(h, 0x85ebca6b);
		h = h ^ (h >>> 13);
		h = mul32(h, 0xc2b2ae35);
		h = h ^ (h >>> 16);
		return h;
	}

	static function mixString(h:Int, s:String):Int {
		var len = s.length, i = 0;
		while (i + 4 <= len) {
			var w = StringTools.fastCodeAt(s, i) | (StringTools.fastCodeAt(s, i + 1) << 8) | (StringTools.fastCodeAt(s, i + 2) << 16)
				| Fir.lsl32(StringTools.fastCodeAt(s, i + 3), 24);
			h = mix(h, w);
			i += 4;
		}
		var w = 0;
		switch (len & 3) {
			case 3:
				w = (StringTools.fastCodeAt(s, i + 2) << 16) | (StringTools.fastCodeAt(s, i + 1) << 8) | StringTools.fastCodeAt(s, i);
				h = mix(h, w);
			case 2:
				w = (StringTools.fastCodeAt(s, i + 1) << 8) | StringTools.fastCodeAt(s, i);
				h = mix(h, w);
			case 1:
				h = mix(h, StringTools.fastCodeAt(s, i));
			case _:
		}
		return h ^ len;
	}

	static function mixDouble(h:Int, f:Float):Int {
		var bits = haxe.io.FPHelper.doubleToI64(f);
		var hi = bits.high, lo = bits.low;
		if ((hi & 0x7FF00000) == 0x7FF00000 && (lo | (hi & 0xFFFFF)) != 0) {
			hi = 0x7FF00000;
			lo = 1;
		} else if (hi == 0x80000000 && lo == 0)
			hi = 0;
		return mix(mix(h, lo), hi);
	}

	public static function caml_hash(count:Int, limit:Int, seed:Int, obj:Dynamic):OInt {
		var sz = limit < 0 || limit > 256 ? 256 : limit;
		var num = count;
		var h = seed;
		var queue:Array<Dynamic> = [obj];
		var rd = 0;
		while (rd < queue.length && num > 0) {
			var v:Dynamic = queue[rd++];
			if (Fir.isInteger(v)) {
				h = mix(h, hashInt(v));
				num--;
			} else if (Std.isOfType(v, String)) {
				h = mixString(h, v);
				num--;
			} else if (Std.isOfType(v, haxe.io.Bytes)) {
				h = mixString(h, Fir.bytesToString(v));
				num--;
			} else if (isInt64(v)) {
				h = mix(h, i64(v).high ^ i64(v).low);
				num--;
			} else if (Std.isOfType(v, Float)) {
				h = mixDouble(h, v);
				num--;
			} else if (Std.isOfType(v, Array)) {
				var b:Array<Dynamic> = v;
				var tag:Int = b[0];
				if (tag == 248) {
					h = mix(h, b[2]);
					num--;
				} else if (tag == 250) {
					queue.push(b[1]);
				} else if (tag == 245) {
					// continuations all hash the same
				} else if (tag == 254) {
					h = mix(h, ((b.length - 1) << 10) | tag);
					for (i in 1...b.length) {
						h = mixDouble(h, b[i]);
						if (--num <= 0)
							break;
					}
				} else {
					h = mix(h, ((b.length - 1) << 10) | tag);
					for (i in 1...b.length) {
						if (queue.length >= sz)
							break;
						queue.push(b[i]);
					}
				}
			}
		}
		h = finalMix(h);
		return h & 0x3FFFFFFF;
	}

	public static function caml_string_hash(seed:Int, s:String):OInt
		return finalMix(mixString(seed, s)) & 0x3FFFFFFF;

	// numbers to and from strings

	public static function intStr(f:Float):String {
		if (f == 0)
			return "0";
		var neg = f < 0;
		if (neg)
			f = 0.0 - f; // not -f: eval keeps an Int argument as a 32-bit Int, and -min_int overflows
		if (f < 2147483648.0)
			return (neg ? "-" : "") + Std.string(Std.int(f));
		var s = "";
		while (f >= 1) {
			var d = f % 10;
			s = Std.string(Std.int(d)) + s;
			f = Math.ffloor(f / 10);
		}
		return (neg ? "-" : "") + s;
	}

	/** a C format: flags, width, precision, conversion **/
	static function parseFormat(fmt:String):{flags:String, width:Int, prec:Int, conv:String} {
		var i = 1, n = fmt.length;
		var flags = "";
		while (i < n && "-+ #0".indexOf(fmt.charAt(i)) >= 0)
			flags += fmt.charAt(i++);
		var width = 0;
		while (i < n && fmt.charCodeAt(i) >= 48 && fmt.charCodeAt(i) <= 57)
			width = width * 10 + fmt.charCodeAt(i++) - 48;
		var prec = -1;
		if (i < n && fmt.charAt(i) == ".") {
			i++;
			prec = 0;
			while (i < n && fmt.charCodeAt(i) >= 48 && fmt.charCodeAt(i) <= 57)
				prec = prec * 10 + fmt.charCodeAt(i++) - 48;
		}
		return {flags: flags, width: width, prec: prec, conv: fmt.charAt(n - 1)};
	}

	static function pad(s:String, flags:String, width:Int, numeric:Bool):String {
		if (s.length >= width)
			return s;
		if (flags.indexOf("-") >= 0)
			return StringTools.rpad(s, " ", width);
		if (numeric && flags.indexOf("0") >= 0) {
			var sign = "";
			if (s.length > 0 && "+- ".indexOf(s.charAt(0)) >= 0) {
				sign = s.charAt(0);
				s = s.substr(1);
			}
			if (StringTools.startsWith(s, "0x") || StringTools.startsWith(s, "0X")) {
				sign += s.substr(0, 2);
				s = s.substr(2);
			}
			return sign + StringTools.lpad(s, "0", width - sign.length);
		}
		return StringTools.lpad(s, " ", width);
	}

	static function unsigned(n:Int):Float
		return n < 0 ? n + 4294967296.0 : n;

	static function radix(f:Float, base:Int, upper:Bool):String {
		if (f == 0)
			return "0";
		var digits = upper ? "0123456789ABCDEF" : "0123456789abcdef";
		var s = "";
		while (f >= 1) {
			s = digits.charAt(Std.int(f % base)) + s;
			f = Math.ffloor(f / base);
		}
		return s;
	}

	/** n as an unsigned number of [bits] bits **/
	static function uradix(n:OInt, bits:Int, base:Int, upper:Bool):String {
		#if (hl || jvm || cpp)
		if (bits > 32)
			return u64radix(n & haxe.Int64.make(0x7FFFFFFF, -1), base, upper);
		#elseif (python || php || lua)
		if (bits > 32) {
			var conv = base == 16 ? "x" : (base == 8 ? "o" : "d");
			#if lua
			conv = "%" + conv;
			#end
			var s:String =
				#if python
				python.Syntax.code("format({0} & 9223372036854775807, {1})", n, conv);
				#elseif php
				php.Syntax.code("({1} == 16 ? dechex({0} & PHP_INT_MAX) : ({1} == 8 ? decoct({0} & PHP_INT_MAX) : (string)({0} & PHP_INT_MAX)))", n, base);
				#else
				lua.Syntax.code("string.format({1}, {0} & 0x7FFFFFFFFFFFFFFF)", n, conv);
				#end
			return upper ? s.toUpperCase() : s;
		}
		#end
		return base == 10 ? intStr(unsigned(Fir.toInt(n))) : radix(unsigned(Fir.toInt(n)), base, upper);
	}

	public static function caml_format_int(fmt:String, n:OInt):String
		return formatInt(fmt, n, Fir.INT_BITS);

	static function formatInt(fmt:String, n:OInt, bits:Int):String {
		var f = parseFormat(fmt);
		var s = switch (f.conv) {
			case "x": (f.flags.indexOf("#") >= 0 && n != 0 ? "0x" : "") + uradix(n, bits, 16, false);
			case "X": (f.flags.indexOf("#") >= 0 && n != 0 ? "0X" : "") + uradix(n, bits, 16, true);
			case "o": (f.flags.indexOf("#") >= 0 && n != 0 ? "0" : "") + uradix(n, bits, 8, false);
			case "u": uradix(n, bits, 10, false);
			case _:
				var s = bits <= 32 ? intStr(Fir.toInt(n)) : #if (hl || jvm || cpp) haxe.Int64.toStr(n) #else Std.string(n) #end;
				if (n >= 0 && f.flags.indexOf("+") >= 0) "+" + s else if (n >= 0 && f.flags.indexOf(" ") >= 0) " " + s else s;
		}
		if (f.prec >= 0) {
			var neg = StringTools.startsWith(s, "-");
			var digits = neg ? s.substr(1) : s;
			if (digits.length < f.prec)
				s = (neg ? "-" : "") + StringTools.lpad(digits, "0", f.prec);
		}
		return pad(s, f.prec >= 0 ? StringTools.replace(f.flags, "0", "") : f.flags, f.width, true);
	}

	public static function caml_format_float(fmt:String, x:Float):String {
		var f = parseFormat(fmt);
		var prec = f.prec < 0 ? 6 : f.prec;
		var alt = f.flags.indexOf("#") >= 0;
		var s = switch (f.conv) {
			case "e": firrt.Fmt.e(x, prec, alt, false);
			case "E": firrt.Fmt.e(x, prec, alt, true);
			case "f" | "F": firrt.Fmt.f(x, prec, alt);
			case "g": firrt.Fmt.g(x, prec, alt, false);
			case "G": firrt.Fmt.g(x, prec, alt, true);
			case _: firrt.Fmt.g(x, prec, alt, false);
		}
		if (!StringTools.startsWith(s, "-")) {
			if (f.flags.indexOf("+") >= 0)
				s = "+" + s;
			else if (f.flags.indexOf(" ") >= 0)
				s = " " + s;
		}
		return pad(s, f.flags, f.width, Math.isFinite(x));
	}

	public static function caml_hexstring_of_float(x:Float, prec:Int, style:Int):String
		return firrt.Fmt.h(x, prec, style == "H".code);

	/** an int as caml_hash mixes it: its tagged value, an intnat folded to 32 bits **/
	static function hashInt(v:OInt):Int {
		#if (hl || jvm || cpp)
		var t = v + v + 1; // 64 bits hold it
		return ((t >> 32) ^ (t < 0 ? -1 : 0) ^ t).low;
		#elseif (python || php || lua)
		var t = v + v + 1; // 64 bits hold it
		var sign = 0;
		if (t < 0)
			sign = -1;
		return Fir.wrap32(Fir.lxor(Fir.lxor(Fir.asr(t, 32), sign), t));
		#else
		return Fir.add32(Fir.add32(v, v), 1);
		#end
	}

	public static function caml_int_of_string(s:String):OInt {
		if (Fir.INT_BITS > 32) {
			var r = parseInt64(s, Fir.INT_BITS, "int_of_string");
			return Fir.ofHalves(r.high, r.low);
		}
		return parseInt(s, 32);
	}

	/** an int of 32 bits **/
	static function parseInt(s:String, bits:Int):Int {
		var i = 0, n = s.length, sign = 1, base = 10, signed = true;
		if (i < n && s.charAt(i) == "-") {
			sign = -1;
			i++;
		} else if (i < n && s.charAt(i) == "+")
			i++;
		if (i + 1 < n && s.charAt(i) == "0") {
			switch (s.charAt(i + 1)) {
				case "x" | "X":
					base = 16;
					i += 2;
				case "o" | "O":
					base = 8;
					i += 2;
				case "b" | "B":
					base = 2;
					i += 2;
				case "u" | "U":
					signed = false;
					i += 2;
				case _:
			}
		}
		var res = 0.0, start = i;
		while (i < n) {
			var c = s.charCodeAt(i);
			if (c == "_".code && i > start) {
				i++;
				continue;
			}
			var d = c >= 48 && c <= 57 ? c - 48 : (c >= 97 && c <= 102 ? c - 87 : (c >= 65 && c <= 70 ? c - 55 : 99));
			if (d >= base)
				return failwith("int_of_string");
			res = res * base + d;
			i++;
		}
		if (i == start)
			return failwith("int_of_string");
		if (base == 10 && signed) {
			if (sign > 0 && res > 2147483647.0 || sign < 0 && res > 2147483648.0)
				return failwith("int_of_string");
		} else if (res > 4294967295.0)
			return failwith("int_of_string");
		var r = sign * res;
		if (r > 2147483647.0)
			r -= 4294967296.0;
		return Std.int(r);
	}

	public static function caml_float_of_string(s:String):Float {
		var t = StringTools.replace(StringTools.trim(s), "_", "");
		switch (t) {
			case "nan" | "+nan" | "-nan" | "NaN":
				return Math.NaN;
			case "inf" | "+inf" | "infinity" | "+infinity" | "Infinity":
				return Math.POSITIVE_INFINITY;
			case "-inf" | "-infinity" | "-Infinity":
				return Math.NEGATIVE_INFINITY;
		}
		var neg = t.charAt(0) == "-", i = t.charAt(0) == "-" || t.charAt(0) == "+" ? 1 : 0;
		if (t.length > i + 1 && t.charAt(i) == "0" && (t.charAt(i + 1) == "x" || t.charAt(i + 1) == "X")) {
			var f = floatOfHex(t.substr(i + 2));
			return neg ? Fir.fneg(f) : f;
		}
		if (t.length == 0 || !~/^[+-]?([0-9]+\.?[0-9]*|\.[0-9]+)([eE][+-]?[0-9]+)?$/.match(t))
			return failwith("float_of_string");
		return Std.parseFloat(t);
	}

	/** a hexadecimal float after its 0x, as runtime/floats.c reads it **/
	static function floatOfHex(s:String):Float {
		var hi = 0, lo = 0; // the mantissa: 60 bits at most
		var nBits = 0, mBits = 0, xBits = 0, point = -1, exp = 0.0;
		var i = 0;
		while (i < s.length) {
			var c = s.charCodeAt(i++);
			if (c == ".".code) {
				if (point >= 0)
					return failwith("float_of_string");
				point = nBits;
			} else if (c == "p".code || c == "P".code) {
				var r = s.substr(i);
				if (!~/^[+-]?[0-9]+$/.match(r))
					return failwith("float_of_string");
				exp = Std.parseFloat(r);
				if (exp <= -2147483648.0)
					return 0.0;
				if (exp >= 2147483647.0)
					return hi == 0 && lo == 0 ? 0.0 : Math.POSITIVE_INFINITY;
				i = s.length;
			} else {
				var d = if (c >= "0".code && c <= "9".code) c - "0".code
					else if (c >= "A".code && c <= "F".code) c - "A".code + 10
					else if (c >= "a".code && c <= "f".code) c - "a".code + 10
					else -1;
				if (d < 0)
					return failwith("float_of_string");
				nBits += 4;
				if (d == 0 && hi == 0 && lo == 0)
					continue;
				if (mBits < 60) {
					hi = (hi << 4) | (lo >>> 28);
					lo = Fir.lsl32(lo, 4) | d;
					mBits += 4;
				} else {
					if (d != 0)
						lo |= 1; // to odd, for the rounding that follows
					xBits += 4;
				}
			}
		}
		if (nBits == 0)
			return failwith("float_of_string");
		var f = hi * 4294967296.0 + (lo < 0 ? lo + 4294967296.0 : lo);
		var adj = xBits + (point >= 0 ? point - nBits : 0);
		var e = exp + adj;
		if (e > 1e5)
			return f == 0 ? 0.0 : Math.POSITIVE_INFINITY;
		if (e < -1e5)
			return 0.0;
		return ldexp(f, Std.int(e));
	}

	public static function caml_classify_float(x:Float):OInt {
		if (Math.isNaN(x))
			return 4;
		if (!Math.isFinite(x))
			return 3;
		if (x == 0)
			return 2;
		return Math.abs(x) < 2.2250738585072014e-308 ? 1 : 0;
	}


	// int32 and nativeint: ints of 32 bits

	public static function caml_int32_format(fmt:String, n:Int):String
		return formatInt(fmt, n, 32);

	public static function caml_nativeint_format(fmt:String, n:Int):String
		return formatInt(fmt, n, 32);

	public static function caml_int32_of_string(s:String):Int
		return parseInt(s, 32);

	public static function caml_nativeint_of_string(s:String):Int
		return parseInt(s, 32);

	static function div32(a:Int, b:Int):Int {
		if (b == 0)
			raise("Division_by_zero");
		return Fir.divu32(a, b);
	}

	static function mod32(a:Int, b:Int):Int {
		if (b == 0)
			raise("Division_by_zero");
		return Fir.modu32(a, b);
	}

	public static function caml_int32_of_int(a:Dynamic):Dynamic
		return Fir.wrap32(a);

	public static function caml_int32_to_int(a:Int):OInt
		return a;

	public static function caml_int32_neg(a:Dynamic):Dynamic
		return Fir.neg32(a);

	public static function caml_int32_of_float(a:Dynamic):Dynamic
		return Fir.intoffloat32(a);

	public static function caml_int32_to_float(a:Dynamic):Dynamic
		return Fir.floatofint(a);

	public static function caml_int32_of_int32(a:Dynamic):Dynamic
		return a;

	public static function caml_int32_to_int32(a:Dynamic):Dynamic
		return a;

	public static function caml_int32_of_nativeint(a:Dynamic):Dynamic
		return a;

	public static function caml_int32_to_nativeint(a:Dynamic):Dynamic
		return a;

	public static function caml_int32_add(a:Int, b:Int):Int
		return Fir.add32(a, b);

	public static function caml_int32_sub(a:Int, b:Int):Int
		return Fir.sub32(a, b);

	public static function caml_int32_mul(a:Int, b:Int):Int
		return Fir.mul32(a, b);

	public static function caml_int32_div(a:Int, b:Int):Int
		return div32(a, b);

	public static function caml_int32_mod(a:Int, b:Int):Int
		return mod32(a, b);

	public static function caml_int32_and(a:Int, b:Int):Int
		return a & b;

	public static function caml_int32_or(a:Int, b:Int):Int
		return a | b;

	public static function caml_int32_xor(a:Int, b:Int):Int
		return a ^ b;

	public static function caml_int32_shift_left(a:Int, b:Int):Int
		return Fir.lsl32(a, b);

	public static function caml_int32_shift_right(a:Int, b:Int):Int
		return Fir.asr32(a, b);

	public static function caml_int32_shift_right_unsigned(a:Int, b:Int):Int
		return Fir.lsr32(a, b);

	public static function caml_int32_compare(a:Int, b:Int):OInt
		return Fir.compareInt(a, b);

	public static function caml_int32_eq(a:Int, b:Int):OInt
		return Fir.eq(a, b);

	public static function caml_int32_ne(a:Int, b:Int):OInt
		return Fir.ne(a, b);

	public static function caml_int32_lt(a:Int, b:Int):OInt
		return Fir.lt(a, b);

	public static function caml_int32_gt(a:Int, b:Int):OInt
		return Fir.gt(a, b);

	public static function caml_int32_le(a:Int, b:Int):OInt
		return Fir.le(a, b);

	public static function caml_int32_ge(a:Int, b:Int):OInt
		return Fir.ge(a, b);

	public static function caml_nativeint_of_int(a:Dynamic):Dynamic
		return Fir.wrap32(a);

	public static function caml_nativeint_to_int(a:Int):OInt
		return a;

	public static function caml_nativeint_neg(a:Dynamic):Dynamic
		return Fir.neg32(a);

	public static function caml_nativeint_of_float(a:Dynamic):Dynamic
		return Fir.intoffloat32(a);

	public static function caml_nativeint_to_float(a:Dynamic):Dynamic
		return Fir.floatofint(a);

	public static function caml_nativeint_of_int32(a:Dynamic):Dynamic
		return a;

	public static function caml_nativeint_to_int32(a:Dynamic):Dynamic
		return a;

	public static function caml_nativeint_of_nativeint(a:Dynamic):Dynamic
		return a;

	public static function caml_nativeint_to_nativeint(a:Dynamic):Dynamic
		return a;

	public static function caml_nativeint_add(a:Int, b:Int):Int
		return Fir.add32(a, b);

	public static function caml_nativeint_sub(a:Int, b:Int):Int
		return Fir.sub32(a, b);

	public static function caml_nativeint_mul(a:Int, b:Int):Int
		return Fir.mul32(a, b);

	public static function caml_nativeint_div(a:Int, b:Int):Int
		return div32(a, b);

	public static function caml_nativeint_mod(a:Int, b:Int):Int
		return mod32(a, b);

	public static function caml_nativeint_and(a:Int, b:Int):Int
		return a & b;

	public static function caml_nativeint_or(a:Int, b:Int):Int
		return a | b;

	public static function caml_nativeint_xor(a:Int, b:Int):Int
		return a ^ b;

	public static function caml_nativeint_shift_left(a:Int, b:Int):Int
		return Fir.lsl32(a, b);

	public static function caml_nativeint_shift_right(a:Int, b:Int):Int
		return Fir.asr32(a, b);

	public static function caml_nativeint_shift_right_unsigned(a:Int, b:Int):Int
		return Fir.lsr32(a, b);

	public static function caml_nativeint_compare(a:Int, b:Int):OInt
		return Fir.compareInt(a, b);

	public static function caml_nativeint_eq(a:Int, b:Int):OInt
		return Fir.eq(a, b);

	public static function caml_nativeint_ne(a:Int, b:Int):OInt
		return Fir.ne(a, b);

	public static function caml_nativeint_lt(a:Int, b:Int):OInt
		return Fir.lt(a, b);

	public static function caml_nativeint_gt(a:Int, b:Int):OInt
		return Fir.gt(a, b);

	public static function caml_nativeint_le(a:Int, b:Int):OInt
		return Fir.le(a, b);

	public static function caml_nativeint_ge(a:Int, b:Int):OInt
		return Fir.ge(a, b);

	public static function caml_int32_bits_of_float(f:Float):Int
		return haxe.io.FPHelper.floatToI32(f32(f));

	public static function caml_int32_float_of_bits(i:Int):Float
		return haxe.io.FPHelper.i32ToFloat(i);

	// int64: haxe.Int64, in a box where that is an int's type (a native 64-bit integer)

	public static inline function box64(x:haxe.Int64):Dynamic
		return #if (hl || jvm || cpp) new Boxed64(x) #else x #end;

	public static inline function isInt64(v:Dynamic):Bool
		return #if (hl || jvm || cpp) Std.isOfType(v, Boxed64) #else haxe.Int64.isInt64(v) #end;

	public static function caml_int64_make(high:Int, low:Int):Dynamic
		return box64(haxe.Int64.make(high, low));

	public static inline function i64(x:Dynamic):haxe.Int64
		return #if (hl || jvm || cpp) (x : Boxed64).v #else x #end;

	public static function caml_int64_of_int(a:OInt):Dynamic
		return box64(#if (hl || jvm || cpp) a #else haxe.Int64.make(Fir.highHalf(a), Fir.toInt(a)) #end);

	public static function caml_int64_to_int(a:Dynamic):OInt
		return Fir.ofHalves(i64(a).high, i64(a).low);

	public static function caml_int64_of_int32(a:Int):Dynamic
		return box64(haxe.Int64.ofInt(a));

	public static function caml_int64_to_int32(a:Dynamic):Int
		return i64(a).low;

	public static function caml_int64_of_nativeint(a:Int):Dynamic
		return box64(haxe.Int64.ofInt(a));

	public static function caml_int64_to_nativeint(a:Dynamic):Int
		return i64(a).low;

	public static function caml_int32_of_int64(a:Dynamic):Int
		return i64(a).low;

	public static function caml_nativeint_of_int64(a:Dynamic):Int
		return i64(a).low;

	public static function caml_int64_neg(a:Dynamic):Dynamic
		return box64(-i64(a));

	public static function caml_int64_add(a:Dynamic, b:Dynamic):Dynamic
		return box64(i64(a) + i64(b));

	public static function caml_int64_sub(a:Dynamic, b:Dynamic):Dynamic
		return box64(i64(a) - i64(b));

	public static function caml_int64_mul(a:Dynamic, b:Dynamic):Dynamic
		return box64(i64(a) * i64(b));

	public static function caml_int64_div(a:Dynamic, b:Dynamic):Dynamic {
		if (i64(b) == 0)
			raise("Division_by_zero");
		return box64(i64(a) / i64(b));
	}

	public static function caml_int64_mod(a:Dynamic, b:Dynamic):Dynamic {
		if (i64(b) == 0)
			raise("Division_by_zero");
		return box64(i64(a) % i64(b));
	}

	public static function caml_int64_and(a:Dynamic, b:Dynamic):Dynamic
		return box64(i64(a) & i64(b));

	public static function caml_int64_or(a:Dynamic, b:Dynamic):Dynamic
		return box64(i64(a) | i64(b));

	public static function caml_int64_xor(a:Dynamic, b:Dynamic):Dynamic
		return box64(i64(a) ^ i64(b));

	public static function caml_int64_shift_left(a:Dynamic, b:Int):Dynamic
		return box64(i64(a) << b);

	public static function caml_int64_shift_right(a:Dynamic, b:Int):Dynamic
		return box64(i64(a) >> b);

	public static function caml_int64_shift_right_unsigned(a:Dynamic, b:Int):Dynamic
		return box64(i64(a) >>> b);

	public static function caml_int64_compare(a:Dynamic, b:Dynamic):OInt {
		var c = haxe.Int64.compare(i64(a), i64(b));
		return c < 0 ? -1 : (c > 0 ? 1 : 0);
	}

	public static function caml_int64_eq(a:Dynamic, b:Dynamic):OInt
		return caml_int64_compare(a, b) == 0 ? 1 : 0;

	public static function caml_int64_ne(a:Dynamic, b:Dynamic):OInt
		return caml_int64_compare(a, b) != 0 ? 1 : 0;

	public static function caml_int64_lt(a:Dynamic, b:Dynamic):OInt
		return caml_int64_compare(a, b) < 0 ? 1 : 0;

	public static function caml_int64_gt(a:Dynamic, b:Dynamic):OInt
		return caml_int64_compare(a, b) > 0 ? 1 : 0;

	public static function caml_int64_le(a:Dynamic, b:Dynamic):OInt
		return caml_int64_compare(a, b) <= 0 ? 1 : 0;

	public static function caml_int64_ge(a:Dynamic, b:Dynamic):OInt
		return caml_int64_compare(a, b) >= 0 ? 1 : 0;

	public static function caml_int64_of_float(f:Float):Dynamic
		return box64(Math.isNaN(f) ? haxe.Int64.ofInt(0) : haxe.Int64.fromFloat(f < 0 ? Math.fceil(f) : Math.ffloor(f)));

	public static function caml_int64_to_float(a:Dynamic):Float {
		var x = i64(a);
		return x.high * 4294967296.0 + (x.low < 0 ? x.low + 4294967296.0 : x.low);
	}

	/** f rounded to a single-precision float **/
	public static function f32(f:Float):Float {
		// past the largest float32 and half its last place: infinity (Python cannot pack it)
		if (Math.abs(f) >= 3.4028235677973366e38 && Math.isFinite(f))
			return f > 0 ? Math.POSITIVE_INFINITY : Math.NEGATIVE_INFINITY;
		return haxe.io.FPHelper.i32ToFloat(haxe.io.FPHelper.floatToI32(f));
	}

	public static function caml_int64_bits_of_float(f:Float):Dynamic {
		var b = haxe.io.FPHelper.doubleToI64(f); // shared by the calls: copied
		return box64(haxe.Int64.make(b.high, b.low));
	}

	public static function caml_int64_float_of_bits(a:Dynamic):Float
		return haxe.io.FPHelper.i64ToDouble(i64(a).low, i64(a).high);

	static function u64radix(x:haxe.Int64, base:Int, upper:Bool):String {
		if (x == 0)
			return "0";
		var digits = upper ? "0123456789ABCDEF" : "0123456789abcdef";
		var s = "";
		var b = haxe.Int64.ofInt(base);
		while (x != 0) {
			var q = haxe.Int64.divMod(x >>> 1, b);
			// unsigned division by halving: x = 2 * (x >>> 1) + (x & 1)
			var r = q.modulus * 2 + (x & 1);
			var quot = q.quotient * 2;
			if (r >= b) {
				r -= b;
				quot += 1;
			}
			s = digits.charAt(r.low) + s;
			x = quot;
		}
		return s;
	}

	public static function caml_int64_format(fmt:String, a:Dynamic):String {
		var f = parseFormat(fmt);
		var x = i64(a);
		var s = switch (f.conv) {
			case "x": u64radix(x, 16, false);
			case "X": u64radix(x, 16, true);
			case "o": u64radix(x, 8, false);
			case "u": u64radix(x, 10, false);
			case _:
				var s = haxe.Int64.toStr(x);
				if (x >= 0 && f.flags.indexOf("+") >= 0) "+" + s else if (x >= 0 && f.flags.indexOf(" ") >= 0) " " + s else s;
		}
		return pad(s, f.flags, f.width, true);
	}

	public static function caml_int64_of_string(s:String):Dynamic
		return box64(parseInt64(s, 64, "Int64.of_string"));

	/** an int of [bits] bits (63 or 64): decimal is signed, other bases unsigned **/
	static function parseInt64(s:String, bits:Int, what:String):haxe.Int64 {
		var i = 0, n = s.length, neg = false, base = 10, signedDec = true;
		if (i < n && (s.charAt(i) == "-" || s.charAt(i) == "+")) {
			neg = s.charAt(i) == "-";
			i++;
		}
		if (i + 1 < n && s.charAt(i) == "0" && "xXoObBuU".indexOf(s.charAt(i + 1)) >= 0) {
			base = switch (s.charAt(i + 1).toLowerCase()) {
				case "x": 16;
				case "o": 8;
				case "b": 2;
				case _: 10;
			}
			signedDec = false;
			i += 2;
		}
		var limit = switch (base) {
			case 2: haxe.Int64.make(0x7FFFFFFF, -1);
			case 8: haxe.Int64.make(0x1FFFFFFF, -1);
			case 16: haxe.Int64.make(0x0FFFFFFF, -1);
			case _: haxe.Int64.make(0x19999999, 0x99999999);
		}
		var res = haxe.Int64.ofInt(0), start = i;
		while (i < n) {
			var c = s.charCodeAt(i);
			if (c == "_".code && i > start) {
				i++;
				continue;
			}
			var d = c >= 48 && c <= 57 ? c - 48 : (c >= 97 && c <= 102 ? c - 87 : (c >= 65 && c <= 70 ? c - 55 : 99));
			if (d >= base || haxe.Int64.ucompare(res, limit) > 0)
				return failwith(what);
			var m = res * base;
			res = m + d;
			if (haxe.Int64.ucompare(res, m) < 0)
				return failwith(what);
			i++;
		}
		if (i == start)
			return failwith(what);
		var top = haxe.Int64.make(bits == 64 ? 0x80000000 : 0x40000000, 0);
		if (signedDec && haxe.Int64.ucompare(res, top) >= 0 && !(neg && res == top))
			return failwith(what);
		if (bits < 64 && haxe.Int64.ucompare(res, haxe.Int64.make(0x80000000, 0)) >= 0)
			return failwith(what);
		return neg ? -res : res;
	}


	// floats

	public static function caml_floor_float(x:Float):Float
		return Math.ffloor(x);

	public static function caml_ceil_float(x:Float):Float
		return Math.fceil(x);

	public static function caml_trunc_float(x:Float):Float
		return x < 0 ? Math.fceil(x) : Math.ffloor(x);

	/** half away from zero **/
	public static function caml_round_float(x:Float):Float {
		if (!Math.isFinite(x))
			return x;
		var a = Math.abs(x);
		var r = Math.ffloor(a);
		if (a - r >= 0.5) // exact: a and its floor are close
			r += 1;
		return x < 0 ? -r : (x == 0 ? x : r);
	}

	public static function caml_sqrt_float(x:Float):Float
		return x < 0 ? Math.NaN : Math.sqrt(x);

	public static function caml_exp_float(x:Float):Float
		return Math.exp(x);

	public static function caml_log_float(x:Float):Float
		return x < 0 ? Math.NaN : (x == 0 ? Math.NEGATIVE_INFINITY : Math.log(x));

	public static function caml_log10_float(x:Float):Float
		return caml_log_float(x) / Math.log(10);

	public static function caml_log2_float(x:Float):Float
		return caml_log_float(x) / Math.log(2);

	public static function caml_log1p_float(x:Float):Float
		return caml_log_float(1 + x);

	public static function caml_expm1_float(x:Float):Float
		return Math.exp(x) - 1;

	public static function caml_sin_float(x:Float):Float
		return Math.sin(x);

	public static function caml_cos_float(x:Float):Float
		return Math.cos(x);

	public static function caml_tan_float(x:Float):Float
		return Math.tan(x);

	public static function caml_asin_float(x:Float):Float
		return Math.asin(x);

	public static function caml_acos_float(x:Float):Float
		return Math.acos(x);

	public static function caml_atan_float(x:Float):Float
		return Math.atan(x);

	public static function caml_atan2_float(y:Float, x:Float):Float
		return Math.atan2(y, x);

	public static function caml_sinh_float(x:Float):Float
		return (Math.exp(x) - Math.exp(-x)) / 2;

	public static function caml_cosh_float(x:Float):Float
		return (Math.exp(x) + Math.exp(-x)) / 2;

	public static function caml_tanh_float(x:Float):Float {
		var a = Math.exp(x), b = Math.exp(-x);
		return a == Math.POSITIVE_INFINITY ? 1 : (b == Math.POSITIVE_INFINITY ? -1 : (a - b) / (a + b));
	}

	public static function caml_hypot_float(x:Float, y:Float):Float
		return Math.sqrt(x * x + y * y);

	public static function caml_power_float(x:Float, y:Float):Float
		return Math.pow(x, y);

	public static function caml_fmod_float(x:Float, y:Float):Float {
		if (y == 0 || !Math.isFinite(x))
			return Math.NaN;
		if (!Math.isFinite(y))
			return x;
		var q = x / y;
		q = q < 0 ? Math.fceil(q) : Math.ffloor(q);
		return x - q * y;
	}

	public static function caml_copysign_float(x:Float, y:Float):Float
		return (y < 0 || (y == 0 && Fir.fdiv(1, y) < 0)) == (x < 0 || (x == 0 && Fir.fdiv(1, x) < 0)) ? x : Fir.fneg(x);

	public static function caml_signbit_float(x:Float):OInt
		return x < 0 || (x == 0 && Fir.fdiv(1, x) < 0) ? 1 : 0;

	public static function caml_modf_float(x:Float):Dynamic {
		var i = caml_trunc_float(x);
		return [0, Math.isFinite(x) ? x - i : (Math.isNaN(x) ? x : 0.0), i];
	}

	public static function caml_frexp_float(x:Float):Dynamic {
		var f = frexp(x);
		return [0, f.m, f.e];
	}

	/** x = m * 2^e, 0.5 <= |m| < 1 (m = x and e = 0 for 0, infinities and NaN), from x's bits **/
	static function frexp(x:Float):{m:Float, e:Int} {
		if (x == 0 || !Math.isFinite(x))
			return {m: x, e: 0};
		var b = haxe.io.FPHelper.doubleToI64(x);
		var be = (b.high >>> 20) & 0x7FF;
		if (be == 0) {
			var f = frexp(x * 18014398509481984.0); // 2^54
			return {m: f.m, e: f.e - 54};
		}
		return {m: haxe.io.FPHelper.i64ToDouble(b.low, (b.high & 0x800FFFFF) | (1022 << 20)), e: be - 1022};
	}

	public static function caml_ldexp_float(x:Float, e:Int):Float
		return ldexp(x, e);

	/** x * 2^e, rounded once **/
	public static function ldexp(x:Float, e:Int):Float {
		if (x == 0 || !Math.isFinite(x) || e == 0)
			return x;
		var f = frexp(x);
		var m = f.m, t = f.e + e; // x * 2^e = m * 2^t
		if (t > 1024)
			return m * Math.POSITIVE_INFINITY;
		if (t < -1075)
			return m * 0.0;
		if (t == -1075) // between 0 and the least subnormal: ties to 0, which is even
			return Math.abs(m) > 0.5 ? (m > 0 ? 5e-324 : -5e-324) : m * 0.0;
		// 2^(t-1) is exact (t-1 >= -1075 + 1 - 1 ... -1074), and 2m is exact
		return (m * 2) * Math.pow(2, t - 1);
	}

	public static function caml_nextafter_float(x:Float, y:Float):Float {
		if (Math.isNaN(x) || Math.isNaN(y))
			return Math.NaN;
		if (x == y)
			return y;
		if (x == 0)
			return y > 0 ? 5e-324 : -5e-324;
		var b = haxe.io.FPHelper.doubleToI64(x);
		b = (y > x) == (x > 0) ? b + 1 : b - 1;
		return haxe.io.FPHelper.i64ToDouble(b.low, b.high);
	}

	public static function caml_floatarray_make(n:Int, v:Dynamic):Dynamic
		return floats(n, v);

	// strings and bytes

	public static function caml_create_bytes(n:Int):Dynamic {
		if (n < 0)
			invalidArg("Bytes.create");
		return haxe.io.Bytes.alloc(n);
	}

	public static function caml_string_get(s:String, i:Int):OInt {
		if (i < 0 || i >= s.length)
			invalidArg("index out of bounds");
		return StringTools.fastCodeAt(s, i);
	}

	public static function caml_bytes_get(b:haxe.io.Bytes, i:Int):OInt {
		if (i < 0 || i >= b.length)
			invalidArg("index out of bounds");
		return b.get(i);
	}

	public static function caml_bytes_set(b:haxe.io.Bytes, i:Int, c:Int):OInt {
		if (i < 0 || i >= b.length)
			invalidArg("index out of bounds");
		b.set(i, c);
		return 0;
	}

	public static function caml_blit_bytes(src:haxe.io.Bytes, sofs:Int, dst:haxe.io.Bytes, dofs:Int, len:Int):OInt {
		dst.blit(dofs, src, sofs, len);
		return 0;
	}

	public static function caml_blit_string(src:String, sofs:Int, dst:haxe.io.Bytes, dofs:Int, len:Int):OInt {
		for (i in 0...len)
			dst.set(dofs + i, StringTools.fastCodeAt(src, sofs + i));
		return 0;
	}

	public static function caml_fill_bytes(b:haxe.io.Bytes, ofs:Int, len:Int, c:Int):OInt {
		b.fill(ofs, len, c);
		return 0;
	}

	public static function caml_ml_bytes_length(b:haxe.io.Bytes):OInt
		return b.length;

	public static function caml_ml_string_length(s:String):OInt
		return s.length;

	public static function caml_bytes_of_string(s:String):Dynamic
		return Fir.bytesOfString(s);

	public static function caml_string_of_bytes(b:Dynamic):String
		return Fir.bytesToString(b);

	// arrays: blocks

	public static function caml_make_vect(n:Int, v:Dynamic):Dynamic {
		if (n < 0 || n > (Fir.isFloat(v) ? MAX_WOSIZE >> 1 : MAX_WOSIZE))
			invalidArg("Array.make");
		var a:Array<Dynamic> = [n > 0 && Fir.isFloat(v) ? 254 : 0];
		for (_ in 0...n)
			a.push(v);
		return a;
	}

	public static function caml_array_make(n:Int, v:Dynamic):Dynamic
		return caml_make_vect(n, v);

	public static function caml_make_float_vect(n:Int):Dynamic
		return floats(n, 0.0);

	public static function caml_floatarray_create(n:Int):Dynamic
		return floats(n, 0.0);

	public static function caml_array_create_float(n:Int):Dynamic
		return floats(n, 0.0);

	/** a float array: tag 254, as OCaml has it **/
	/** the largest block, as on a 32-bit system (Sys.max_array_length) **/
	static inline var MAX_WOSIZE = 4194303;

	static function floats(n:Int, v:Float):Dynamic {
		if (n < 0 || n > MAX_WOSIZE >> 1)
			invalidArg("Array.make");
		var a:Array<Dynamic> = [n == 0 ? 0 : 254]; // empty: the one empty array of OCaml
		for (_ in 0...n)
			a.push(v);
		return a;
	}

	public static function caml_array_get(a:Array<Dynamic>, i:Int):Dynamic {
		if (i < 0 || i >= a.length - 1)
			invalidArg("index out of bounds");
		return a[i + 1];
	}

	public static function caml_array_set(a:Array<Dynamic>, i:Int, v:Dynamic):OInt {
		if (i < 0 || i >= a.length - 1)
			invalidArg("index out of bounds");
		a[i + 1] = v;
		return 0;
	}

	public static function caml_floatarray_get(a:Array<Dynamic>, i:Int):Dynamic
		return caml_array_get(a, i);

	public static function caml_floatarray_set(a:Array<Dynamic>, i:Int, v:Dynamic):OInt
		return caml_array_set(a, i, v);

	public static function caml_floatarray_unsafe_get(a:Array<Dynamic>, i:Int):Dynamic
		return a[i + 1];

	public static function caml_floatarray_unsafe_set(a:Array<Dynamic>, i:Int, v:Dynamic):OInt {
		a[i + 1] = v;
		return 0;
	}

	public static function caml_array_sub(a:Array<Dynamic>, ofs:Int, len:Int):Dynamic {
		var r:Array<Dynamic> = [len == 0 ? 0 : a[0]];
		for (i in 0...len)
			r.push(a[ofs + 1 + i]);
		return r;
	}

	public static function caml_floatarray_sub(a:Array<Dynamic>, ofs:Int, len:Int):Dynamic
		return caml_array_sub(a, ofs, len);

	public static function caml_array_append(a:Array<Dynamic>, b:Array<Dynamic>):Dynamic {
		var r = a.concat(b.slice(1));
		if (a.length == 1)
			r[0] = b[0];
		if (r.length == 1)
			r[0] = 0;
		return r;
	}

	public static function caml_floatarray_append(a:Array<Dynamic>, b:Array<Dynamic>):Dynamic
		return caml_array_append(a, b);

	public static function caml_array_concat(l:Dynamic):Dynamic {
		var r:Array<Dynamic> = [0];
		while (Std.isOfType(l, Array)) {
			var a:Array<Dynamic> = (l : Array<Dynamic>)[1];
			if (r.length == 1 && a.length > 1)
				r[0] = a[0];
			for (i in 1...a.length)
				r.push(a[i]);
			l = (l : Array<Dynamic>)[2];
		}
		return r;
	}

	public static function caml_array_blit(a:Array<Dynamic>, aofs:Int, b:Array<Dynamic>, bofs:Int, len:Int):OInt {
		if (a == b && aofs < bofs) {
			var i = len - 1;
			while (i >= 0) {
				b[bofs + 1 + i] = a[aofs + 1 + i];
				i--;
			}
		} else
			for (i in 0...len)
				b[bofs + 1 + i] = a[aofs + 1 + i];
		return 0;
	}

	public static function caml_floatarray_blit(a:Array<Dynamic>, aofs:Int, b:Array<Dynamic>, bofs:Int, len:Int):OInt
		return caml_array_blit(a, aofs, b, bofs, len);

	public static function caml_array_fill(a:Array<Dynamic>, ofs:Int, len:Int, v:Dynamic):OInt {
		for (i in 0...len)
			a[ofs + 1 + i] = v;
		return 0;
	}

	public static function caml_floatarray_fill(a:Array<Dynamic>, ofs:Int, len:Int, v:Dynamic):OInt
		return caml_array_fill(a, ofs, len, v);

	// blocks and Obj

	public static function caml_obj_tag(v:Dynamic):OInt {
		if (Std.isOfType(v, Array))
			return (v : Array<Dynamic>)[0];
		if (Fir.isInteger(v))
			return 1000;
		if (Std.isOfType(v, String) || Std.isOfType(v, haxe.io.Bytes))
			return 252;
		if (Std.isOfType(v, Float))
			return 253;
		if (Std.isOfType(v, Clo))
			return 247;
		return 1001;
	}

	public static function caml_obj_block(tag:Int, size:Int):Dynamic {
		if (tag == 255 || (tag == 252 && size == 0))
			invalidArg("Obj.new_block");
		var a:Array<Dynamic> = [tag];
		for (_ in 0...size)
			a.push(0);
		return a;
	}

	public static function caml_obj_dup(v:Dynamic):Dynamic
		return Std.isOfType(v, Array) ? (v : Array<Dynamic>).copy() : v;

	// recursive values (let rec x = ... where x is not a function): a dummy, then its contents

	public static function caml_alloc_dummy(size:Int):Dynamic {
		var b:Array<Dynamic> = [0];
		for (_ in 0...size)
			b.push(0);
		return b;
	}

	public static function caml_alloc_dummy_float(size:Int):Dynamic {
		var b:Array<Dynamic> = [254];
		for (_ in 0...size)
			b.push(0.0);
		return b;
	}

	public static function caml_alloc_dummy_function(_:Int, arity:Int):Dynamic
		return new Clo(arity, null);

	public static function caml_alloc_dummy_infix(_:Int, arity:Int, _:Int):Dynamic
		return new Clo(arity, null);

	public static function caml_update_dummy(dummy:Dynamic, v:Dynamic):OInt {
		if (Std.isOfType(dummy, Clo) && Std.isOfType(v, Clo)) {
			var d:Clo = dummy, c:Clo = v;
			d.arity = c.arity;
			d.code = c.code;
		} else if (Std.isOfType(dummy, Array) && Std.isOfType(v, Array)) {
			var d:Array<Dynamic> = dummy, b:Array<Dynamic> = v;
			d.resize(0);
			for (x in b)
				d.push(x);
		} else
			failwith("caml_update_dummy: this recursive value is not supported");
		return 0;
	}

	public static function caml_obj_make_forward(b:Array<Dynamic>, v:Dynamic):OInt {
		b[0] = 250;
		b[1] = v;
		return 0;
	}

	public static function caml_lazy_make_forward(v:Dynamic):Dynamic
		return [250, v];

	public static function caml_lazy_update_to_forcing(v:Dynamic):OInt {
		var b:Array<Dynamic> = v;
		if (Std.isOfType(v, Array) && b[0] == 246) {
			b[0] = 244;
			return 0;
		}
		return 1;
	}

	public static function caml_lazy_update_to_forward(v:Dynamic):OInt {
		(v : Array<Dynamic>)[0] = 250;
		return 0;
	}

	public static function caml_lazy_reset_to_lazy(v:Dynamic):OInt {
		(v : Array<Dynamic>)[0] = 246;
		return 0;
	}

	// atomics and domains: one domain

	public static function caml_atomic_make_contended(v:Dynamic):Dynamic
		return [0, v];

	public static function caml_atomic_load(r:Array<Dynamic>):Dynamic
		return r[1];

	public static function caml_atomic_exchange(r:Array<Dynamic>, v:Dynamic):Dynamic {
		var old = r[1];
		r[1] = v;
		return old;
	}

	public static function caml_atomic_cas(r:Array<Dynamic>, o:Dynamic, n:Dynamic):OInt {
		if (Fir.same(r[1], o)) {
			r[1] = n;
			return 1;
		}
		return 0;
	}

	public static function caml_atomic_fetch_add(r:Array<Dynamic>, n:OInt):OInt {
		var old:OInt = r[1];
		r[1] = Fir.add(old, n);
		return old;
	}

	static var dls:Dynamic = [0];

	public static function caml_domain_dls_get(_:Dynamic):Dynamic
		return dls;

	public static function caml_domain_dls_set(v:Dynamic):OInt {
		dls = v;
		return 0;
	}

	public static function caml_domain_dls_compare_and_set(o:Dynamic, n:Dynamic):OInt {
		if (!Fir.same(dls, o))
			return 0;
		dls = n;
		return 1;
	}

	public static function caml_ml_domain_unique_token(_:Dynamic):Dynamic
		return 0;

	public static function caml_ml_domain_id(_:Dynamic):OInt
		return 0;

	public static function caml_recommended_domain_count(_:Dynamic):OInt
		return 1;

	// channels: 0, 1 and 2 are the standard ones; a file opened has a descriptor from 3, and its
	// contents are read, or written back, whole

	static var chans:Array<Chan> = [];
	static var files:Map<Int, {path:String, append:Bool}> = new Map();
	static var nextFd = 3;

	public static function sysError(msg:String):Dynamic
		return raise("Sys_error", msg);

	static function flagList(l:Dynamic):Array<Int> {
		var r = [];
		while (Std.isOfType(l, Array)) {
			r.push((l : Array<Dynamic>)[1]);
			l = (l : Array<Dynamic>)[2];
		}
		return r;
	}

	public static function caml_sys_open(path:String, flags:Dynamic, perm:Int):OInt {
		var fl = flagList(flags);
		// Open_rdonly Open_wronly Open_append Open_creat Open_trunc Open_excl Open_binary Open_text Open_nonblock
		var write = fl.indexOf(1) >= 0 || fl.indexOf(2) >= 0;
		var exists = Fs.exists(path);
		if (exists && fl.indexOf(5) >= 0 && fl.indexOf(3) >= 0)
			sysError(path + ": File exists");
		if (!exists && fl.indexOf(3) < 0)
			sysError(path + ": No such file or directory");
		if (exists && write && Fs.isDirectory(path))
			sysError(path + ": Is a directory");
		if (!exists || (write && fl.indexOf(4) >= 0))
			Fs.write(path, "");
		var fd = nextFd++;
		files.set(fd, {path: path, append: fl.indexOf(2) >= 0});
		return fd;
	}

	public static function caml_sys_close(fd:Int):OInt {
		files.remove(fd);
		return 0;
	}

	public static function caml_ml_open_descriptor_out(fd:Int):Dynamic {
		var c = new Chan(fd);
		chans.push(c);
		return c;
	}

	public static function caml_ml_open_descriptor_in(fd:Int):Dynamic
		return new Chan(fd);

	public static function caml_ml_out_channels_list(_:Dynamic):Dynamic {
		var l:Dynamic = 0;
		for (c in chans)
			l = [0, c, l];
		return l;
	}

	public static function caml_ml_set_channel_name(c:Chan, name:String):OInt {
		c.name = name;
		return 0;
	}

	public static function caml_ml_set_binary_mode(c:Chan, b:Int):OInt {
		c.binary = b != 0;
		return 0;
	}

	public static function caml_ml_is_binary_mode(c:Chan):OInt
		return c.binary ? 1 : 0;

	public static function caml_ml_set_buffered(c:Chan, b:Int):OInt {
		c.buffered = b != 0;
		if (!c.buffered)
			caml_ml_flush(c);
		return 0;
	}

	public static function caml_ml_is_buffered(c:Chan):OInt
		return c.buffered ? 1 : 0;

	public static function caml_channel_descriptor(c:Chan):OInt
		return c.fd;

	static inline function written(c:Chan):Int {
		if (c.closed)
			sysError("Bad file descriptor");
		if (!c.buffered)
			caml_ml_flush(c);
		return 0;
	}

	public static function caml_ml_output(c:Chan, s:String, ofs:Int, len:Int):OInt {
		c.out.add(ofs == 0 && len == s.length ? s : s.substr(ofs, len));
		return written(c);
	}

	public static function caml_ml_output_bytes(c:Chan, b:haxe.io.Bytes, ofs:Int, len:Int):OInt {
		for (i in 0...len)
			c.out.addChar(b.get(ofs + i));
		return written(c);
	}

	public static function caml_ml_output_partial(c:Chan, b:haxe.io.Bytes, ofs:Int, len:Int):OInt {
		caml_ml_output_bytes(c, b, ofs, len);
		return len;
	}

	public static function caml_ml_output_char(c:Chan, ch:Int):OInt {
		c.out.addChar(ch & 0xFF);
		return written(c);
	}

	public static function caml_ml_output_int(c:Chan, n:Int):OInt {
		for (i in 0...4)
			c.out.addChar((n >>> (24 - 8 * i)) & 255);
		return written(c);
	}

	public static function caml_ml_output_bigarray(c:Chan, ba:Ba, ofs:Int, len:Int):OInt {
		for (i in 0...len)
			c.out.addChar(ba.byte(ofs + i));
		return written(c);
	}

	public static function caml_ml_flush(c:Chan):OInt {
		if (c.out.length == 0)
			return 0;
		var data = c.out.toString();
		c.out = new StringBuf();
		var f = files.get(c.fd);
		if (f == null) {
			if (c.fd <= 2)
				write(c.fd, data);
			else
				sysError("Bad file descriptor");
			return 0;
		}
		var content = Fs.exists(f.path) ? Fs.read(f.path) : "";
		if (f.append) {
			content += data;
			c.offset = content.length;
		} else {
			while (content.length < c.offset)
				content += String.fromCharCode(0);
			content = content.substr(0, c.offset) + data + content.substr(c.offset + data.length);
			c.offset += data.length;
		}
		Fs.write(f.path, content);
		return 0;
	}

	public static function caml_ml_close_channel(c:Chan):OInt {
		if (c.closed)
			return 0;
		caml_ml_flush(c);
		chans.remove(c);
		c.input = "";
		c.pos = 0;
		c.closed = true;
		return 0;
	}

	public static function caml_ml_pos_out(c:Chan):OInt
		return c.offset + c.out.length;

	public static function caml_ml_pos_out_64(c:Chan):Dynamic
		return box64(haxe.Int64.ofInt(Fir.toInt(caml_ml_pos_out(c))));

	public static function caml_ml_seek_out(c:Chan, pos:Int):OInt {
		caml_ml_flush(c);
		c.offset = pos;
		return 0;
	}

	public static function caml_ml_seek_out_64(c:Chan, pos:Dynamic):OInt
		return caml_ml_seek_out(c, i64(pos).low);

	static function flushAll():Void
		for (c in chans)
			caml_ml_flush(c);

	static var stdinText:String = null;

	static function readStdin():String {
		if (stdinText == null) {
			#if js
			stdinText = js.Syntax.code("(function() { try { return require('fs').readFileSync(0, 'latin1'); } catch (e) { return ''; } })()");
			#elseif python
			stdinText = python.Syntax.code("__import__('sys').stdin.buffer.read().decode('latin1')");
			#elseif sys
			var b = Sys.stdin().readAll();
			var buf = new StringBuf();
			for (i in 0...b.length)
				buf.addChar(b.get(i));
			stdinText = buf.toString();
			#else
			stdinText = "";
			#end
		}
		return stdinText;
	}

	static function fill(c:Chan):Void {
		if (c.closed)
			sysError("Bad file descriptor");
		if (c.input == null) {
			var f = files.get(c.fd);
			c.input = c.fd == 0 ? readStdin() : (f != null ? Fs.read(f.path) : "");
		}
	}

	public static function caml_ml_input_char(c:Chan):OInt {
		fill(c);
		if (c.pos >= c.input.length)
			raise("End_of_file");
		return StringTools.fastCodeAt(c.input, c.pos++);
	}

	public static function caml_ml_input_int(c:Chan):OInt {
		var n = 0;
		for (_ in 0...4)
			n = Fir.lsl32(n, 8) | Fir.toInt(caml_ml_input_char(c));
		return n;
	}

	public static function caml_ml_input(c:Chan, b:haxe.io.Bytes, ofs:Int, len:Int):OInt {
		fill(c);
		var n = c.input.length - c.pos;
		if (n > len)
			n = len;
		if (n < 0)
			n = 0;
		for (i in 0...n)
			b.set(ofs + i, StringTools.fastCodeAt(c.input, c.pos + i));
		c.pos += n;
		return n;
	}

	public static function caml_ml_input_bigarray(c:Chan, ba:Ba, ofs:Int, len:Int):OInt {
		fill(c);
		var n = c.input.length - c.pos;
		if (n > len)
			n = len;
		if (n < 0)
			n = 0;
		for (i in 0...n)
			ba.setByte(ofs + i, StringTools.fastCodeAt(c.input, c.pos + i));
		c.pos += n;
		return n;
	}

	public static function caml_ml_input_scan_line(c:Chan):OInt {
		fill(c);
		var i = c.pos;
		while (i < c.input.length) {
			if (StringTools.fastCodeAt(c.input, i) == 10)
				return i - c.pos + 1;
			i++;
		}
		return c.pos - i; // not -(i - c.pos): -0 on JS, which is not 0 to Fir.same
	}

	public static function caml_ml_pos_in(c:Chan):OInt
		return c.pos;

	public static function caml_ml_pos_in_64(c:Chan):Dynamic
		return box64(haxe.Int64.ofInt(c.pos));

	public static function caml_ml_seek_in(c:Chan, pos:Int):OInt {
		fill(c);
		c.pos = pos;
		return 0;
	}

	public static function caml_ml_seek_in_64(c:Chan, pos:Dynamic):OInt
		return caml_ml_seek_in(c, i64(pos).low);

	public static function caml_ml_channel_size(c:Chan):OInt {
		var f = files.get(c.fd);
		if (f != null) {
			caml_ml_flush(c);
			if (c.input != null && chans.indexOf(c) < 0)
				return c.input.length;
			return Fs.read(f.path).length;
		}
		fill(c);
		return c.input.length;
	}

	public static function caml_ml_channel_size_64(c:Chan):Dynamic
		return box64(haxe.Int64.ofInt(Fir.toInt(caml_ml_channel_size(c))));

	// output to the descriptors

	static function write(fd:Int, s:String):Void {
		var toErr = fd == 2;
		#if js
		js.Syntax.code("({0} ? process.stderr : process.stdout).write(Buffer.from({1}, 'latin1'))", toErr, s);
		#elseif python
		python.Syntax.code("(__import__('sys').stderr if {0} else __import__('sys').stdout).buffer.write({1}.encode('latin1'))", toErr, s);
		python.Syntax.code("(__import__('sys').stderr if {0} else __import__('sys').stdout).buffer.flush()", toErr);
		#elseif sys
		var b = haxe.io.Bytes.alloc(s.length);
		for (i in 0...s.length)
			b.set(i, StringTools.fastCodeAt(s, i));
		(toErr ? Sys.stderr() : Sys.stdout()).write(b);
		#else
		trace(s);
		#end
	}

	static function exit(code:Int):Void
		throw new firrt.Fir.Halt(code);

	// the system

	public static function caml_sys_get_config(_:Dynamic):Dynamic
		return [0, "Unix", 32, 0];

	/** the program (the script the target runs) and its arguments **/
	static function argv():Array<Dynamic> {
		var a:Array<Dynamic> = [0];
		for (s in Fs.args())
			a.push(s);
		return a;
	}

	public static function caml_sys_executable_name(_:Dynamic):String
		return argv()[1];

	public static function caml_sys_get_argv(_:Dynamic):Dynamic
		return [0, argv()[1], argv()];

	public static function caml_sys_argv(_:Dynamic):Dynamic
		return argv();

	public static function caml_sys_getenv(name:String):Dynamic {
		var v = Fs.getEnv(name);
		return v == null ? raise("Not_found") : v;
	}

	public static function caml_sys_exit(code:Int):Dynamic {
		flushAll();
		exit(code);
		return 0;
	}

	public static function caml_sys_time(_:Dynamic):Float
		return haxe.Timer.stamp();

	public static function caml_install_signal_handler(_:Dynamic, _:Dynamic):OInt
		return 0;

	public static function caml_ml_enable_runtime_warnings(_:Dynamic):OInt
		return 0;

	public static function caml_ml_runtime_warnings_enabled(_:Dynamic):OInt
		return 0;

	public static function caml_sys_const_naked_pointers_checked(_:Dynamic):OInt
		return 0;

	// float functions that Haxe's Math lacks

	public static function caml_acosh_float(x:Float):Float
		return Math.log(x + Math.sqrt(x * x - 1));

	public static function caml_asinh_float(x:Float):Float {
		if (x == 0 || !Math.isFinite(x))
			return x;
		var a = Math.abs(x);
		var r = caml_log1p_float(a + a * a / (1 + Math.sqrt(1 + a * a)));
		return x < 0 ? -r : r;
	}

	public static function caml_atanh_float(x:Float):Float {
		var a = Math.abs(x);
		var r = 0.5 * caml_log1p_float(2 * a / (1 - a));
		return x < 0 || (x == 0 && Fir.fdiv(1, x) < 0) ? -r : r;
	}

	public static function caml_cbrt_float(x:Float):Float {
		if (x == 0 || !Math.isFinite(x))
			return x;
		var a = Math.abs(x);
		var y = Math.pow(a, 1 / 3);
		y = y - (y * y * y - a) / (3 * y * y);
		return x < 0 ? -y : y;
	}

	public static function caml_exp2_float(x:Float):Float
		return Math.pow(2, x);

	static function hiWord(x:Float):Int
		return haxe.io.FPHelper.doubleToI64(x).high;

	static function noLow(x:Float):Float
		return haxe.io.FPHelper.i64ToDouble(0, hiWord(x));

	static inline var ERX = 8.45062911510467529297e-01;
	static inline var EFX = 1.28379167095512586316e-01;

	static function erfSmall(x:Float):Float {
		var z = x * x;
		var r = 1.28379167095512558561e-01 + z * (-3.25042107247001499370e-01 + z * (-2.84817495755985104766e-02
			+ z * (-5.77027029648944159157e-03 + z * -2.37630166566501626084e-05)));
		var s = 1 + z * (3.97917223959155352819e-01 + z * (6.50222499887672944485e-02 + z * (5.08130628187576562776e-03
			+ z * (1.32494738004321644526e-04 + z * -3.96022827877536812320e-06))));
		return r / s;
	}

	static function erfPQ(s:Float):Float {
		var p = -2.36211856075265944077e-03 + s * (4.14856118683748331666e-01 + s * (-3.72207876035701323847e-01
			+ s * (3.18346619901161753674e-01 + s * (-1.10894694282396677476e-01 + s * (3.54783043256182359371e-02
			+ s * -2.16637559486879084300e-03)))));
		var q = 1 + s * (1.06420880400844228286e-01 + s * (5.40397917702171048937e-01 + s * (7.18286544141962662868e-02
			+ s * (1.26171219808761642112e-01 + s * (1.36370839120290507362e-02 + s * 1.19844998467991074170e-02)))));
		return p / q;
	}

	/** exp(-x*x - 0.5625) * exp(R/S), for |x| >= 1.25 **/
	static function erfTail(x:Float, ix:Int, bound:Int):Float {
		var s = 1 / (x * x);
		var r:Float, ss:Float;
		if (ix < bound) {
			r = -9.86494403484714822705e-03 + s * (-6.93858572707181764372e-01 + s * (-1.05586262253232909814e+01
				+ s * (-6.23753324503260060396e+01 + s * (-1.62396669462573470355e+02 + s * (-1.84605092906711035994e+02
				+ s * (-8.12874355063065934246e+01 + s * -9.81432934416914548592e+00))))));
			ss = 1 + s * (1.96512716674392571292e+01 + s * (1.37657754143519042600e+02 + s * (4.34565877475229228821e+02
				+ s * (6.45387271733267880336e+02 + s * (4.29008140027567833386e+02 + s * (1.08635005541779435134e+02
				+ s * (6.57024977031928170135e+00 + s * -6.04244152148580987438e-02)))))));
		} else {
			r = -9.86494292470009928597e-03 + s * (-7.99283237680523006574e-01 + s * (-1.77579549177547519889e+01
				+ s * (-1.60636384855821916062e+02 + s * (-6.37566443368389627722e+02 + s * (-1.02509513161107724954e+03
				+ s * -4.83519191608651397019e+02)))));
			ss = 1 + s * (3.03380607434824582924e+01 + s * (3.25792512996573918826e+02 + s * (1.53672958608443695994e+03
				+ s * (3.19985821950859553908e+03 + s * (2.55305040643316442583e+03 + s * (4.74528541206955367215e+02
				+ s * -2.24409524465858183362e+01))))));
		}
		var z = noLow(x);
		return Math.exp(-z * z - 0.5625) * Math.exp((z - x) * (z + x) + r / ss);
	}

	/** erf and erfc as fdlibm (s_erf.c) computes them **/
	public static function caml_erf_float(x:Float):Float {
		if (Math.isNaN(x))
			return x;
		if (!Math.isFinite(x))
			return x > 0 ? 1 : -1;
		var hx = hiWord(x), ix = hx & 0x7FFFFFFF;
		if (ix < 0x3FEB0000) {
			if (ix < 0x3E300000)
				return ix < 0x00800000 ? 0.125 * (8.0 * x + 1.02703333676410069053e+00 * x) : x + EFX * x;
			return x + x * erfSmall(x);
		}
		if (ix < 0x3FF40000) {
			var pq = erfPQ(Math.abs(x) - 1);
			return hx >= 0 ? ERX + pq : -ERX - pq;
		}
		if (ix >= 0x40180000)
			return hx >= 0 ? 1 - 1e-300 : 1e-300 - 1;
		var a = Math.abs(x);
		var r = erfTail(a, ix, 0x4006DB6E);
		return hx >= 0 ? 1 - r / a : r / a - 1;
	}

	public static function caml_erfc_float(x:Float):Float {
		if (Math.isNaN(x))
			return x;
		if (!Math.isFinite(x))
			return x > 0 ? 0 : 2;
		var hx = hiWord(x), ix = hx & 0x7FFFFFFF;
		if (ix < 0x3FEB0000) {
			if (ix < 0x3C700000)
				return 1 - x;
			var y = erfSmall(x);
			if (hx < 0x3FD00000)
				return 1 - (x + x * y);
			var r = x * y;
			r += x - 0.5;
			return 0.5 - r;
		}
		if (ix < 0x3FF40000) {
			var pq = erfPQ(Math.abs(x) - 1);
			return hx >= 0 ? (1 - ERX) - pq : 1 + (ERX + pq);
		}
		if (ix < 0x403C0000) {
			if (hx < 0 && ix >= 0x40180000)
				return 2 - 1e-300;
			var a = Math.abs(x);
			var r = erfTail(a, ix, 0x4006DB6D);
			return hx > 0 ? r / a : 2 - r / a;
		}
		return hx > 0 ? 1e-300 * 1e-300 : 2 - 1e-300;
	}

	/** a * b + c with one rounding, nearly: the product's error is kept (Dekker) **/
	public static function caml_fma_float(a:Float, b:Float, c:Float):Float
		return Fma.fma(a, b, c);

	// 16, 32 and 64 bits in strings, bytes and bigarrays of bytes: little-endian

	static function load(get:Int->Int, len:Int, i:Int, n:Int):Array<Int> {
		if (i < 0 || i + n > len)
			invalidArg("index out of bounds");
		return [for (k in 0...n) get(i + k) & 0xFF];
	}

	static function le16(b:Array<Int>):Int
		return b[0] | (b[1] << 8);

	static function le32(b:Array<Int>, o:Int):Int
		return b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | Fir.lsl32(b[o + 3], 24);

	static function le64(b:Array<Int>):Dynamic
		return box64(haxe.Int64.make(le32(b, 4), le32(b, 0)));

	public static function caml_string_get16(s:String, i:Int):OInt
		return le16(load(k -> StringTools.fastCodeAt(s, k), s.length, i, 2));

	public static function caml_string_get32(s:String, i:Int):OInt
		return le32(load(k -> StringTools.fastCodeAt(s, k), s.length, i, 4), 0);

	public static function caml_string_get64(s:String, i:Int):Dynamic
		return le64(load(k -> StringTools.fastCodeAt(s, k), s.length, i, 8));

	public static function caml_bytes_get16(b:haxe.io.Bytes, i:Int):OInt
		return le16(load(b.get, b.length, i, 2));

	public static function caml_bytes_get32(b:haxe.io.Bytes, i:Int):OInt
		return le32(load(b.get, b.length, i, 4), 0);

	public static function caml_bytes_get64(b:haxe.io.Bytes, i:Int):Dynamic
		return le64(load(b.get, b.length, i, 8));

	static function storeLE(set:(Int, Int) -> Void, len:Int, i:Int, lo:Int, hi:Int, n:Int):Int {
		if (i < 0 || i + n > len)
			invalidArg("index out of bounds");
		for (k in 0...n)
			set(i + k, ((k < 4 ? lo : hi) >>> (8 * (k & 3))) & 0xFF);
		return 0;
	}

	public static function caml_bytes_set16(b:haxe.io.Bytes, i:Int, v:Int):OInt
		return storeLE(b.set, b.length, i, v, 0, 2);

	public static function caml_bytes_set32(b:haxe.io.Bytes, i:Int, v:Int):OInt
		return storeLE(b.set, b.length, i, v, 0, 4);

	public static function caml_bytes_set64(b:haxe.io.Bytes, i:Int, v:Dynamic):OInt
		return storeLE(b.set, b.length, i, i64(v).low, i64(v).high, 8);

	public static function caml_ba_uint8_get16(ba:Ba, i:Int):OInt
		return le16(load(ba.byte, ba.length(), i, 2));

	public static function caml_ba_uint8_get32(ba:Ba, i:Int):OInt
		return le32(load(ba.byte, ba.length(), i, 4), 0);

	public static function caml_ba_uint8_get64(ba:Ba, i:Int):Dynamic
		return le64(load(ba.byte, ba.length(), i, 8));

	public static function caml_ba_uint8_set16(ba:Ba, i:Int, v:Int):OInt
		return storeLE(ba.setByte, ba.length(), i, v, 0, 2);

	public static function caml_ba_uint8_set32(ba:Ba, i:Int, v:Int):OInt
		return storeLE(ba.setByte, ba.length(), i, v, 0, 4);

	public static function caml_ba_uint8_set64(ba:Ba, i:Int, v:Dynamic):OInt
		return storeLE(ba.setByte, ba.length(), i, i64(v).low, i64(v).high, 8);

	public static function caml_bswap16(x:Int):OInt
		return ((x & 0xFF) << 8) | ((x >> 8) & 0xFF);

	static function bswap32(x:Int):Int
		return Fir.lsl32(x & 0xFF, 24) | ((x & 0xFF00) << 8) | ((x >>> 8) & 0xFF00) | (x >>> 24);

	public static function caml_int32_bswap(x:Int):Int
		return bswap32(x);

	public static function caml_nativeint_bswap(x:Int):Int
		return bswap32(x);

	public static function caml_int64_bswap(x:Dynamic):Dynamic
		return box64(haxe.Int64.make(bswap32(i64(x).low), bswap32(i64(x).high)));

	// Bigarray

	static function intArray(a:Dynamic):Array<Int>
		return [for (i in 1...(a : Array<Dynamic>).length) (a : Array<Dynamic>)[i]];

	public static function caml_ba_create(kind:Int, layout:Int, dims:Dynamic):Dynamic
		return Ba.create(kind, layout, intArray(dims));

	public static function caml_ba_get_generic(ba:Ba, idx:Dynamic):Dynamic
		return ba.get(intArray(idx));

	public static function caml_ba_set_generic(ba:Ba, idx:Dynamic, v:Dynamic):OInt {
		ba.set(intArray(idx), v);
		return 0;
	}

	public static function caml_ba_get_1(ba:Ba, i:Int):Dynamic
		return ba.get([i]);

	public static function caml_ba_get_2(ba:Ba, i:Int, j:Int):Dynamic
		return ba.get([i, j]);

	public static function caml_ba_get_3(ba:Ba, i:Int, j:Int, k:Int):Dynamic
		return ba.get([i, j, k]);

	public static function caml_ba_set_1(ba:Ba, i:Int, v:Dynamic):OInt {
		ba.set([i], v);
		return 0;
	}

	public static function caml_ba_set_2(ba:Ba, i:Int, j:Int, v:Dynamic):OInt {
		ba.set([i, j], v);
		return 0;
	}

	public static function caml_ba_set_3(ba:Ba, i:Int, j:Int, k:Int, v:Dynamic):OInt {
		ba.set([i, j, k], v);
		return 0;
	}

	public static function caml_ba_dim(ba:Ba, i:Int):OInt {
		if (i < 0 || i >= ba.dims.length)
			invalidArg("Bigarray.dim");
		return ba.dims[i];
	}

	public static function caml_ba_dim_1(ba:Ba):OInt
		return caml_ba_dim(ba, 0);

	public static function caml_ba_dim_2(ba:Ba):OInt
		return caml_ba_dim(ba, 1);

	public static function caml_ba_dim_3(ba:Ba):OInt
		return caml_ba_dim(ba, 2);

	public static function caml_ba_num_dims(ba:Ba):OInt
		return ba.dims.length;

	public static function caml_ba_kind(ba:Ba):OInt
		return ba.kind;

	public static function caml_ba_layout(ba:Ba):OInt
		return ba.layout;

	public static function caml_ba_change_layout(ba:Ba, layout:Int):Dynamic {
		if (layout == ba.layout)
			return ba;
		var d = ba.dims.copy();
		d.reverse();
		return new Ba(ba.kind, layout, d, ba.data, ba.offset);
	}

	public static function caml_ba_reshape(ba:Ba, dims:Dynamic):Dynamic {
		var d = intArray(dims);
		if (Ba.size(d) != ba.length())
			invalidArg("Bigarray.reshape: size mismatch");
		return new Ba(ba.kind, ba.layout, d, ba.data, ba.offset);
	}

	public static function caml_ba_sub(ba:Ba, ofs:Int, len:Int):Dynamic
		return ba.sub(ofs, len);

	public static function caml_ba_slice(ba:Ba, idx:Dynamic):Dynamic
		return ba.slice(intArray(idx));

	public static function caml_ba_blit(src:Ba, dst:Ba):OInt {
		if (src.dims.join(",") != dst.dims.join(","))
			invalidArg("Bigarray.blit: dimension mismatch");
		var n = src.length();
		var tmp = [for (i in 0...n) src.data[src.offset + i]];
		for (i in 0...n)
			dst.data[dst.offset + i] = dst.norm(tmp[i]);
		return 0;
	}

	public static function caml_ba_fill(ba:Ba, v:Dynamic):OInt {
		for (i in 0...ba.length())
			ba.data[ba.offset + i] = ba.norm(v);
		return 0;
	}

	// Random's generator (runtime/prng.c): LXM, its state an int64 bigarray a, s, x0, x1

	static inline function rotl64(x:haxe.Int64, k:Int):haxe.Int64
		return (x << k) | haxe.Int64.ushr(x, 64 - k);

	public static function caml_lxm_next(st:Ba):Dynamic {
		var d = st.data, o = st.offset;
		var a = i64(d[o]), s = i64(d[o + 1]), q0 = i64(d[o + 2]), q1 = i64(d[o + 3]);
		var m = haxe.Int64.make(0xdaba0b6e, 0xb09322e3);
		var z = s + q0;
		z = (z ^ haxe.Int64.ushr(z, 32)) * m;
		z = (z ^ haxe.Int64.ushr(z, 32)) * m;
		z = z ^ haxe.Int64.ushr(z, 32);
		d[o + 1] = box64(s * haxe.Int64.make(0xd1342543, 0xde82ef95) + a);
		q1 = q1 ^ q0;
		q0 = rotl64(q0, 24);
		q0 = q0 ^ q1 ^ (q1 << 16);
		q1 = rotl64(q1, 37);
		d[o + 2] = box64(q0);
		d[o + 3] = box64(q1);
		return box64(z);
	}

	public static function caml_sys_random_seed(_:Dynamic):Dynamic {
		var a:Array<Dynamic> = [0];
		for (_ in 0...12)
			a.push(Std.random(0x40000000));
		return a;
	}

	// digests

	static function sub(get:Int->Int, ofs:Int, len:Int):haxe.io.Bytes {
		var b = haxe.io.Bytes.alloc(len);
		for (i in 0...len)
			b.set(i, get(ofs + i));
		return b;
	}

	static function md5(b:haxe.io.Bytes):String
		return Fir.bytesToString(haxe.crypto.Md5.make(b));

	public static function caml_md5_string(s:String, ofs:Int, len:Int):String
		return md5(sub(k -> StringTools.fastCodeAt(s, k), ofs, len));

	public static function caml_md5_bytes(b:haxe.io.Bytes, ofs:Int, len:Int):String
		return md5(sub(b.get, ofs, len));

	public static function caml_md5_chan(c:Chan, len:Int):String {
		fill(c);
		var n = c.input.length - c.pos;
		if (len >= 0) {
			if (len > n)
				raise("End_of_file");
			n = len;
		}
		var r = caml_md5_string(c.input, c.pos, n);
		c.pos += n;
		return r;
	}

	public static function caml_blake2_create(hashlen:Int, key:String):Dynamic
		return new Blake2b(hashlen, key);

	public static function caml_blake2_update(st:Blake2b, b:haxe.io.Bytes, ofs:Int, len:Int):OInt {
		for (i in 0...len)
			st.add(b.get(ofs + i));
		return 0;
	}

	public static function caml_blake2_final(st:Blake2b, hashlen:Int):String
		return st.digest();

	public static function caml_blake2_string(hashlen:Int, key:String, s:String, ofs:Int, len:Int):String {
		var st = new Blake2b(hashlen, key);
		for (i in 0...len)
			st.add(StringTools.fastCodeAt(s, ofs + i));
		return st.digest();
	}

	public static function caml_blake2_bytes(hashlen:Int, key:String, b:haxe.io.Bytes, ofs:Int, len:Int):String {
		var st = new Blake2b(hashlen, key);
		for (i in 0...len)
			st.add(b.get(ofs + i));
		return st.digest();
	}

	// Marshal

	public static function caml_output_value_to_string(v:Dynamic, flags:Dynamic):String
		return Marshal.serialize(v, flags);

	public static function caml_output_value_to_bytes(v:Dynamic, flags:Dynamic):Dynamic
		return Fir.bytesOfString(Marshal.serialize(v, flags));

	public static function caml_output_value_to_buffer(b:haxe.io.Bytes, ofs:Int, len:Int, v:Dynamic, flags:Dynamic):OInt {
		var s = Marshal.serialize(v, flags);
		if (s.length > len)
			failwith("Marshal.to_buffer: buffer overflow");
		for (i in 0...s.length)
			b.set(ofs + i, StringTools.fastCodeAt(s, i));
		return s.length;
	}

	public static function caml_output_value(c:Chan, v:Dynamic, flags:Dynamic):OInt {
		c.out.add(Marshal.serialize(v, flags));
		return written(c);
	}

	public static function caml_input_value(c:Chan):Dynamic {
		fill(c);
		if (c.pos >= c.input.length)
			raise("End_of_file");
		if (c.pos + 20 > c.input.length)
			failwith("input_value: truncated object");
		var h = Marshal.header(c.input, c.pos);
		var v = Marshal.deserialize(c.input, c.pos);
		c.pos += h.header + h.data;
		return v;
	}

	public static function caml_input_value_from_bytes(b:haxe.io.Bytes, ofs:Int):Dynamic
		return Marshal.deserialize(Fir.bytesToString(b), ofs);

	public static function caml_marshal_data_size(b:haxe.io.Bytes, ofs:Int):OInt {
		var h = Marshal.header(Fir.bytesToString(b.sub(ofs, b.length - ofs < 32 ? b.length - ofs : 32)), 0);
		return h.header - 16 + h.data;
	}

	// ocamllex and ocamlyacc

	public static function caml_lex_engine(tbl:Dynamic, state:Int, lexbuf:Dynamic):OInt
		return Engines.lex(tbl, state, lexbuf, false);

	public static function caml_new_lex_engine(tbl:Dynamic, state:Int, lexbuf:Dynamic):OInt
		return Engines.lex(tbl, state, lexbuf, true);

	public static function caml_parse_engine(tables:Dynamic, env:Dynamic, cmd:Int, arg:Dynamic):OInt
		return Engines.parse(tables, env, cmd, arg);

	public static function caml_set_parser_trace(b:Int):OInt {
		var old = Engines.trace;
		Engines.trace = b != 0;
		return old ? 1 : 0;
	}

	// ephemerons and weak arrays: a block [251, unused, data, key 0, ...] like OCaml's (Obj.Ephemeron
	// reads its length), an absent key or datum being EMPTY; what they hold is never collected here

	static final EMPTY:Array<Dynamic> = [251];

	public static function caml_ephe_create(n:Int):Dynamic {
		if (n < 0)
			invalidArg("Weak.create");
		var e:Array<Dynamic> = [251, 0];
		for (_ in 0...n + 1)
			e.push(EMPTY);
		return e;
	}

	public static function caml_weak_create(n:Int):Dynamic
		return caml_ephe_create(n);

	static function some(v:Dynamic):Dynamic
		return Fir.same(v, EMPTY) ? 0 : [0, v];

	static function key(e:Array<Dynamic>, i:Int):Int {
		if (i < 0 || i >= e.length - 3)
			invalidArg("Weak.get");
		return i + 3;
	}

	public static function caml_ephe_set_key(e:Array<Dynamic>, i:Int, v:Dynamic):OInt {
		e[key(e, i)] = v;
		return 0;
	}

	public static function caml_ephe_unset_key(e:Array<Dynamic>, i:Int):OInt {
		e[key(e, i)] = EMPTY;
		return 0;
	}

	public static function caml_ephe_get_key(e:Array<Dynamic>, i:Int):Dynamic
		return some(e[key(e, i)]);

	public static function caml_ephe_get_key_copy(e:Array<Dynamic>, i:Int):Dynamic {
		var v = e[key(e, i)];
		return Fir.same(v, EMPTY) ? 0 : some(caml_obj_dup(v));
	}

	public static function caml_ephe_check_key(e:Array<Dynamic>, i:Int):OInt
		return Fir.same(e[key(e, i)], EMPTY) ? 0 : 1;

	public static function caml_ephe_blit_key(a:Array<Dynamic>, i:Int, b:Array<Dynamic>, j:Int, n:Int):OInt {
		var ks = a.slice(i + 3, i + 3 + n);
		for (k in 0...n)
			b[j + 3 + k] = ks[k];
		return 0;
	}

	public static function caml_ephe_set_data(e:Array<Dynamic>, v:Dynamic):OInt {
		e[2] = v;
		return 0;
	}

	public static function caml_ephe_unset_data(e:Array<Dynamic>):OInt {
		e[2] = EMPTY;
		return 0;
	}

	public static function caml_ephe_get_data(e:Array<Dynamic>):Dynamic
		return some(e[2]);

	public static function caml_ephe_get_data_copy(e:Array<Dynamic>):Dynamic
		return Fir.same(e[2], EMPTY) ? 0 : some(caml_obj_dup(e[2]));

	public static function caml_ephe_check_data(e:Array<Dynamic>):OInt
		return Fir.same(e[2], EMPTY) ? 0 : 1;

	public static function caml_ephe_blit_data(a:Array<Dynamic>, b:Array<Dynamic>):OInt {
		b[2] = a[2];
		return 0;
	}

	public static function caml_weak_get(e:Array<Dynamic>, i:Int):Dynamic
		return caml_ephe_get_key(e, i);

	public static function caml_weak_get_copy(e:Array<Dynamic>, i:Int):Dynamic
		return caml_ephe_get_key_copy(e, i);

	public static function caml_weak_check(e:Array<Dynamic>, i:Int):OInt
		return caml_ephe_check_key(e, i);

	public static function caml_weak_blit(a:Array<Dynamic>, i:Int, b:Array<Dynamic>, j:Int, n:Int):OInt
		return caml_ephe_blit_key(a, i, b, j, n);

	// the GC: the host's; its statistics are zeros

	public static function caml_final_register(_:Dynamic, _:Dynamic):OInt
		return 0;

	public static function caml_final_register_called_without_value(_:Dynamic, _:Dynamic):OInt
		return 0;

	public static function caml_final_release(_:Dynamic):OInt
		return 0;

	public static function caml_gc_stat(_:Dynamic):Dynamic
		return ([0, 0.0, 0.0, 0.0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array<Dynamic>);

	public static function caml_gc_quick_stat(_:Dynamic):Dynamic
		return caml_gc_stat(0);

	public static function caml_gc_counters(_:Dynamic):Dynamic
		return ([0, 0.0, 0.0, 0.0] : Array<Dynamic>);

	public static function caml_gc_minor_words(_:Dynamic):Float
		return 0.0;

	static var gcControl:Array<Dynamic> = [0, 262144, 15, 120, 0, 500, 134217728, 2, 1, 44, 100, 70000];

	public static function caml_gc_get(_:Dynamic):Dynamic
		return gcControl.copy();

	public static function caml_gc_set(c:Dynamic):OInt {
		gcControl = (c : Array<Dynamic>).copy();
		return 0;
	}

	public static function caml_gc_minor(_:Dynamic):OInt
		return 0;

	public static function caml_gc_major(_:Dynamic):OInt
		return 0;

	public static function caml_gc_full_major(_:Dynamic):OInt
		return 0;

	public static function caml_gc_compaction(_:Dynamic):OInt
		return 0;

	public static function caml_gc_major_slice(_:Dynamic):OInt
		return 0;

	public static function caml_get_minor_free(_:Dynamic):OInt
		return 0;

	public static function caml_memprof_start(_:Dynamic, _:Dynamic, _:Dynamic):Dynamic
		return [0];

	public static function caml_memprof_stop(_:Dynamic):OInt
		return 0;

	public static function caml_memprof_discard(_:Dynamic):OInt
		return 0;

	public static function caml_runtime_variant(_:Dynamic):String
		return "";

	public static function caml_runtime_parameters(_:Dynamic):String
		return "";

	public static function caml_ml_debug_info_status(_:Dynamic):OInt
		return 0;

	// backtraces: none are recorded

	public static function caml_record_backtrace(_:Dynamic):OInt
		return 0;

	public static function caml_backtrace_status(_:Dynamic):OInt
		return 0;

	public static function caml_get_exception_raw_backtrace(_:Dynamic):Dynamic
		return [0];

	public static function caml_get_current_callstack(_:Dynamic):Dynamic
		return [0];

	public static function caml_get_continuation_callstack(_:Dynamic, _:Dynamic):Dynamic
		return [0];

	public static function caml_convert_raw_backtrace(_:Dynamic):Dynamic
		return [0];

	public static function caml_convert_raw_backtrace_slot(_:Dynamic):Dynamic
		return failwith("Printexc.convert_raw_backtrace_slot: no debug information");

	public static function caml_raw_backtrace_slot(_:Dynamic, _:Dynamic):Dynamic
		return invalidArg("Printexc.get_raw_backtrace_slot: index out of bounds");

	public static function caml_raw_backtrace_next_slot(_:Dynamic):Dynamic
		return 0;

	// one domain, one thread: a mutex that is locked stays so

	public static function caml_ml_mutex_new(_:Dynamic):Dynamic
		return [0, 0];

	public static function caml_ml_mutex_lock(m:Array<Dynamic>):OInt {
		if (Fir.same(m[1], 1))
			sysError("Mutex.lock: Resource deadlock avoided");
		m[1] = 1;
		return 0;
	}

	public static function caml_ml_mutex_try_lock(m:Array<Dynamic>):OInt {
		if (Fir.same(m[1], 1))
			return 0;
		m[1] = 1;
		return 1;
	}

	public static function caml_ml_mutex_unlock(m:Array<Dynamic>):OInt {
		if (!Fir.same(m[1], 1))
			sysError("Mutex.unlock: Operation not permitted");
		m[1] = 0;
		return 0;
	}

	public static function caml_ml_condition_new(_:Dynamic):Dynamic
		return [0];

	public static function caml_ml_condition_wait(_:Dynamic, _:Dynamic):OInt
		return sysError("Condition.wait: no other thread can signal");

	public static function caml_ml_condition_signal(_:Dynamic):OInt
		return 0;

	public static function caml_ml_condition_broadcast(_:Dynamic):OInt
		return 0;

	public static function caml_ml_domain_cpu_relax(_:Dynamic):OInt
		return 0;

	public static function caml_ml_domain_index(_:Dynamic):OInt
		return 0;

	public static function caml_domain_spawn(_:Dynamic, _:Dynamic):Dynamic
		return failwith("Domain.spawn: there is one domain");

	// effects (Effects.hx): %perform, %reperform, %runstack and %resume are functions to apply

	public static function caml_effect(name:String):Dynamic
		return switch (name) {
			case "perform": Effects.perform;
			case "reperform": Effects.reperform;
			case "runstack": Effects.runstack;
			case _: Effects.resume;
		}

	public static function caml_alloc_stack(retc:Dynamic, exnc:Dynamic, effc:Dynamic):Dynamic
		return new Effects.Fiber(retc, exnc, effc);

	public static function caml_continuation_use_noexc(cont:Array<Dynamic>):Dynamic
		return Effects.take(cont);

	/** for Effect.Shallow: the handler of the outermost computation changes **/
	public static function caml_continuation_use_and_update_handler_noexc(cont:Array<Dynamic>, retc:Dynamic, exnc:Dynamic, effc:Dynamic):Dynamic {
		var fs = Effects.take(cont);
		if (Std.isOfType(fs, Array)) {
			var f:Effects.Fiber = fs[fs.length - 1];
			f.retc = retc;
			f.exnc = exnc;
			f.effc = effc;
		}
		return fs;
	}

	// objects (CamlinternalOO): a method by its label, in the object's sorted table

	public static function caml_get_public_method(obj:Array<Dynamic>, tag:Int):Dynamic {
		var meths:Array<Dynamic> = obj[1];
		var li = 3, hi = 2 * (meths[1] : Int) + 1;
		while (li < hi) {
			var mi = ((li + hi) >> 1) | 1;
			if (tag < (meths[mi + 1] : Int))
				hi = mi - 2;
			else
				li = mi;
		}
		return Fir.same(meths[li + 1], tag) ? meths[li] : 0;
	}

	// Obj

	public static function caml_obj_with_tag(tag:Int, v:Array<Dynamic>):Dynamic {
		var r = v.copy();
		r[0] = tag;
		return r;
	}

	public static function caml_obj_add_offset(v:Dynamic, _:Dynamic):Dynamic
		return v;

	public static function caml_obj_raw_field(v:Array<Dynamic>, i:Int):Dynamic
		return v[i + 1];

	public static function caml_obj_set_raw_field(v:Array<Dynamic>, i:Int, x:Dynamic):OInt {
		v[i + 1] = x;
		return 0;
	}

	public static function caml_obj_reachable_words(v:Dynamic):OInt {
		var seen = new Marshal.IdMap();
		var stack:Array<Dynamic> = [v];
		var n = 0;
		while (stack.length > 0) {
			var x:Dynamic = stack.pop();
			if (Fir.isintB(x) || !Std.isOfType(x, Array) && !Std.isOfType(x, String) && !Std.isOfType(x, Float))
				continue;
			if (!Std.isOfType(x, String) && seen.get(x) != null)
				continue;
			if (Std.isOfType(x, Array)) {
				seen.set(x, 1);
				var a:Array<Dynamic> = x;
				n += a.length;
				if (a[0] != 254)
					for (i in 1...a.length)
						stack.push(a[i]);
			} else if (Std.isOfType(x, String))
				n += 1 + ((x : String).length >> 3) + 1;
			else
				n += 2;
		}
		return n;
	}

	// the file system

	public static function caml_sys_file_exists(path:String):OInt
		return Fs.exists(path) ? 1 : 0;

	public static function caml_sys_is_directory(path:String):OInt
		return Fs.isDirectory(path) ? 1 : 0;

	public static function caml_sys_is_regular_file(path:String):OInt
		return Fs.isDirectory(path) ? 0 : 1;

	public static function caml_sys_remove(path:String):OInt {
		Fs.remove(path);
		return 0;
	}

	public static function caml_sys_rename(a:String, b:String):OInt {
		Fs.rename(a, b);
		return 0;
	}

	public static function caml_sys_mkdir(path:String, perm:Int):OInt {
		Fs.mkdir(path, perm);
		return 0;
	}

	public static function caml_sys_rmdir(path:String):OInt {
		Fs.rmdir(path);
		return 0;
	}

	public static function caml_sys_read_directory(path:String):Dynamic {
		var a:Array<Dynamic> = [0];
		for (n in Fs.readDir(path))
			a.push(n);
		return a;
	}

	public static function caml_sys_getcwd(_:Dynamic):String
		return Fs.getCwd();

	public static function caml_sys_chdir(path:String):OInt {
		Fs.setCwd(path);
		return 0;
	}

	public static function caml_sys_isatty(_:Dynamic):OInt
		return 0;

	public static function caml_sys_system_command(cmd:String):OInt
		return Fs.command(cmd);
}

#if (hl || jvm || cpp)
/** an int64 where haxe.Int64 is an int's type **/
class Boxed64 {
	public final v:haxe.Int64;

	public function new(v:haxe.Int64)
		this.v = v;
}
#end
