package ocamlrt;

import firrt.Fir.Clo;

/** Physical identity of blocks, for the sharing Marshal keeps **/
class IdMap {
	#if js
	var m:Dynamic = js.Syntax.code("new Map()");

	public inline function new() {}

	public inline function get(k:Dynamic):Null<Int> {
		var v:Dynamic = m.get(k);
		return v == null ? null : v;
	}

	public inline function set(k:Dynamic, v:Int):Void
		m.set(k, v);
	#elseif python
	var m:Dynamic = python.Syntax.code("{}");

	public inline function new() {}

	public inline function get(k:Dynamic):Null<Int>
		return python.Syntax.code("{0}.get(id({1}))", m, k);

	public inline function set(k:Dynamic, v:Int):Void
		python.Syntax.code("{0}.__setitem__(id({1}), {2})", m, k, v);
	#elseif (php || neko)
	// a float is not an object there, and has no identity to share
	var m = new haxe.ds.ObjectMap<Dynamic, Int>();

	public inline function new() {}

	static inline function isObject(k:Dynamic):Bool
		return #if php php.Syntax.code("is_object({0})", k) #else untyped __dollar__typeof(k) == __dollar__tobject #end;

	public inline function get(k:Dynamic):Null<Int>
		return isObject(k) ? m.get(k) : null;

	public inline function set(k:Dynamic, v:Int):Void
		if (isObject(k))
			m.set(k, v);
	#else
	var m = new haxe.ds.ObjectMap<Dynamic, Int>();

	public inline function new() {}

	public inline function get(k:Dynamic):Null<Int>
		return m.get(k);

	public inline function set(k:Dynamic, v:Int):Void
		m.set(k, v);
	#end
}

/**
	OCaml's marshalling format (runtime/extern.c, runtime/intern.c), so that data goes to and
	comes from native programs. Strings and bytes are both strings there: what comes back is a
	string. Ints are 32 bits here, int32 and nativeint ints: they are written as ints.
**/
class Marshal {
	static inline var MAGIC_SMALL = 0x8495A6BE;
	static inline var MAGIC_BIG = 0x8495A6BF;

	static inline var PREFIX_SMALL_BLOCK = 0x80;
	static inline var PREFIX_SMALL_INT = 0x40;
	static inline var PREFIX_SMALL_STRING = 0x20;
	static inline var CODE_INT8 = 0x0;
	static inline var CODE_INT16 = 0x1;
	static inline var CODE_INT32 = 0x2;
	static inline var CODE_INT64 = 0x3;
	static inline var CODE_SHARED8 = 0x4;
	static inline var CODE_SHARED16 = 0x5;
	static inline var CODE_SHARED32 = 0x6;
	static inline var CODE_SHARED64 = 0x14;
	static inline var CODE_BLOCK32 = 0x8;
	static inline var CODE_BLOCK64 = 0x13;
	static inline var CODE_STRING8 = 0x9;
	static inline var CODE_STRING32 = 0xA;
	static inline var CODE_STRING64 = 0x15;
	static inline var CODE_DOUBLE_BIG = 0xB;
	static inline var CODE_DOUBLE_LITTLE = 0xC;
	static inline var CODE_DOUBLE_ARRAY8_BIG = 0xD;
	static inline var CODE_DOUBLE_ARRAY8_LITTLE = 0xE;
	static inline var CODE_DOUBLE_ARRAY32_BIG = 0xF;
	static inline var CODE_DOUBLE_ARRAY32_LITTLE = 0x7;
	static inline var CODE_DOUBLE_ARRAY64_BIG = 0x16;
	static inline var CODE_DOUBLE_ARRAY64_LITTLE = 0x17;
	static inline var CODE_CODEPOINTER = 0x10;
	static inline var CODE_INFIXPOINTER = 0x11;
	static inline var CODE_CUSTOM = 0x12;
	static inline var CODE_CUSTOM_LEN = 0x18;
	static inline var CODE_CUSTOM_FIXED = 0x19;

	// writing

	var out:StringBuf;
	var len = 0;
	var objs = 0;
	var size32 = 0;
	var size64 = 0;
	var seen:IdMap;

	function new(sharing:Bool) {
		out = new StringBuf();
		seen = sharing ? new IdMap() : null;
	}

	inline function b(x:Int):Void {
		out.addChar(x & 0xFF);
		len++;
	}

	function b16(x:Int):Void {
		b(x >> 8);
		b(x);
	}

	function b32(x:Int):Void {
		b(x >>> 24);
		b(x >>> 16);
		b(x >>> 8);
		b(x);
	}

	function double(f:Float):Void {
		var bits = haxe.io.FPHelper.doubleToI64(f);
		for (i in 0...4)
			b(bits.low >>> (8 * i));
		for (i in 0...4)
			b(bits.high >>> (8 * i));
	}

	/** a custom block of bigarray.c: its dimensions and its elements, big-endian **/
	function bigarray(a:Ba):Void {
		var nd = a.dims.length, sz32 = (4 + nd) * 4, sz64 = (4 + nd) * 8;
		b(CODE_CUSTOM_LEN);
		var id = "_bigarr02";
		for (i in 0...id.length)
			b(StringTools.fastCodeAt(id, i));
		b(0);
		b32(sz32);
		b32(0);
		b32(sz64);
		b32(nd);
		b32(a.kind | (a.layout == Ba.FORTRAN_LAYOUT ? 0x100 : 0));
		var n = 1;
		for (d in a.dims) {
			if (d < 0xFFFF)
				b16(d);
			else {
				b16(0xFFFF);
				b32(0);
				b32(d);
			}
			n *= d;
		}
		inline function el(i:Int):Dynamic
			return a.data[a.offset + i];
		function b64(x:haxe.Int64) {
			b32(x.high);
			b32(x.low);
		}
		function f64(f:Float) {
			var bits = haxe.io.FPHelper.doubleToI64(f);
			b32(bits.high);
			b32(bits.low);
		}
		switch a.kind {
			case Ba.INT8_SIGNED | Ba.INT8_UNSIGNED | Ba.CHAR:
				for (i in 0...n) b(el(i));
			case Ba.INT16_SIGNED | Ba.INT16_UNSIGNED:
				for (i in 0...n) b16(el(i));
			case Ba.FLOAT16:
				for (i in 0...n) b16(Ba.halfBits(el(i)));
			case Ba.INT32:
				for (i in 0...n) b32(el(i));
			case Ba.FLOAT32:
				for (i in 0...n) b32(haxe.io.FPHelper.floatToI32(el(i)));
			case Ba.COMPLEX32:
				for (i in 0...n) {
					b32(haxe.io.FPHelper.floatToI32(el(i)[1]));
					b32(haxe.io.FPHelper.floatToI32(el(i)[2]));
				}
			case Ba.FLOAT64:
				for (i in 0...n) f64(el(i));
			case Ba.INT64:
				for (i in 0...n) b64(Prims.i64(el(i)));
			case Ba.COMPLEX64:
				for (i in 0...n) {
					f64(el(i)[1]);
					f64(el(i)[2]);
				}
			case _: // INT and NATIVEINT, 4 bytes each if they fit (here, 31 bits for an int)
				var wide = false;
				if (a.kind == Ba.INT)
					for (i in 0...n) {
						var x:firrt.OInt = el(i);
						if (x < -0x40000000 || x > 0x3FFFFFFF)
							wide = true;
					}
				b(wide ? 1 : 0);
				for (i in 0...n) {
					var x:firrt.OInt = a.kind == Ba.INT ? el(i) : (el(i) : Int);
					if (wide)
						b32(firrt.Fir.highHalf(x));
					b32(firrt.Fir.toInt(x));
				}
		}
		size32 += 2 + ((sz32 + 3) >> 2);
		size64 += 2 + ((sz64 + 7) >> 3);
		objs++;
	}

	function str(s:String):Void {
		var n = s.length;
		if (n < 0x20)
			b(PREFIX_SMALL_STRING + n);
		else if (n < 0x100) {
			b(CODE_STRING8);
			b(n);
		} else {
			b(CODE_STRING32);
			b32(n);
		}
		for (i in 0...n)
			b(StringTools.fastCodeAt(s, i));
		size32 += 1 + Std.int((n + 4) / 4);
		size64 += 1 + Std.int((n + 8) / 8);
		objs++;
	}

	function int(n:firrt.OInt):Void {
		if (!firrt.Fir.fits32(n)) {
			b(CODE_INT64);
			b32(firrt.Fir.highHalf(n));
			b32(firrt.Fir.toInt(n));
			return;
		}
		var n = firrt.Fir.toInt(n);
		if (n >= 0 && n < 0x40)
			b(PREFIX_SMALL_INT + n);
		else if (n >= -128 && n < 128) {
			b(CODE_INT8);
			b(n);
		} else if (n >= -32768 && n < 32768) {
			b(CODE_INT16);
			b16(n);
		} else {
			b(CODE_INT32);
			b32(n);
		}
	}

	/** v, and the blocks whose fields are still to write **/
	function value(v:Dynamic, stack:Array<Dynamic>):Void {
		if (firrt.Fir.isInteger(v)) {
			int(v);
			return;
		}
		if (seen != null && !Std.isOfType(v, String)) {
			var i = seen.get(v);
			if (i != null) {
				var d = objs - i;
				if (d < 0x100) {
					b(CODE_SHARED8);
					b(d);
				} else if (d < 0x10000) {
					b(CODE_SHARED16);
					b16(d);
				} else {
					b(CODE_SHARED32);
					b32(d);
				}
				return;
			}
		}
		inline function record()
			if (seen != null)
				seen.set(v, objs);
		if (Std.isOfType(v, String)) {
			str(v);
		} else if (Std.isOfType(v, haxe.io.Bytes)) {
			record();
			str(firrt.Fir.bytesToString(v));
		} else if (Prims.isInt64(v)) {
			record();
			var x = Prims.i64(v);
			b(CODE_CUSTOM_FIXED);
			b("_".code);
			b("j".code);
			b(0);
			b32(x.high);
			b32(x.low);
			size32 += 4;
			size64 += 3;
			objs++;
		} else if (Std.isOfType(v, Ba)) {
			record();
			bigarray(v);
		} else if (Std.isOfType(v, Float)) {
			record();
			b(CODE_DOUBLE_LITTLE);
			double(v);
			size32 += 3;
			size64 += 2;
			objs++;
		} else if (Std.isOfType(v, Array)) {
			var a:Array<Dynamic> = v;
			var tag:Int = a[0];
			var sz = a.length - 1;
			if (sz == 0) {
				// an atom: not shared, not counted
				b(PREFIX_SMALL_BLOCK + tag);
				return;
			}
			if (tag == 245)
				Prims.invalidArg("output_value: continuation value");
			record();
			if (tag == 254) {
				if (sz < 0x100) {
					b(CODE_DOUBLE_ARRAY8_LITTLE);
					b(sz);
				} else {
					b(CODE_DOUBLE_ARRAY32_LITTLE);
					b32(sz);
				}
				for (i in 1...a.length)
					double(a[i]);
				size32 += 1 + 2 * sz;
				size64 += 1 + sz;
				objs++;
				return;
			}
			if (tag < 16 && sz < 8)
				b(PREFIX_SMALL_BLOCK + tag + (sz << 4));
			else {
				b(CODE_BLOCK32);
				b32(firrt.Fir.lsl32(sz, 10) | tag);
			}
			size32 += 1 + sz;
			size64 += 1 + sz;
			objs++;
			stack.push(a);
			stack.push(1);
		} else if (Std.isOfType(v, Clo)) {
			Prims.invalidArg("output_value: functional value");
		} else
			Prims.invalidArg("output_value: abstract value (Custom)");
	}

	/** v marshalled: the header, then the data **/
	public static function serialize(v:Dynamic, flags:Dynamic):String {
		var sharing = true;
		var l:Dynamic = flags;
		while (Std.isOfType(l, Array)) {
			if (firrt.Fir.same((l : Array<Dynamic>)[1], 0))
				sharing = false;
			l = (l : Array<Dynamic>)[2];
		}
		var m = new Marshal(sharing);
		var stack:Array<Dynamic> = [];
		m.value(v, stack);
		while (stack.length > 0) {
			var i:Int = stack.pop();
			var a:Array<Dynamic> = stack[stack.length - 1];
			if (i >= a.length) {
				stack.pop();
				continue;
			}
			stack.push(i + 1);
			m.value(a[i], stack);
		}
		var h = new Marshal(false);
		h.b32(MAGIC_SMALL);
		h.b32(m.len);
		h.b32(m.seen == null ? 0 : m.objs);
		h.b32(m.size32);
		h.b32(m.size64);
		return h.out.toString() + m.out.toString();
	}

	// reading

	var src:String;
	var pos:Int;
	var table:Array<Dynamic>;
	var objects:Array<Array<Dynamic>> = [];

	function reader(src:String, pos:Int) {
		this.src = src;
		this.pos = pos;
	}

	inline function u8():Int
		return StringTools.fastCodeAt(src, pos++);

	function u16():Int {
		var x = u8() << 8;
		return x | u8();
	}

	function u32():Int {
		var x = firrt.Fir.lsl32(u8(), 24);
		x |= u8() << 16;
		x |= u8() << 8;
		return x | u8();
	}

	function readDouble(little:Bool):Float {
		var bs = [for (_ in 0...8) u8()];
		if (!little)
			bs.reverse();
		var lo = bs[0] | (bs[1] << 8) | (bs[2] << 16) | firrt.Fir.lsl32(bs[3], 24);
		var hi = bs[4] | (bs[5] << 8) | (bs[6] << 16) | firrt.Fir.lsl32(bs[7], 24);
		return haxe.io.FPHelper.i64ToDouble(lo, hi);
	}

	function readString(n:Int):String {
		var s = src.substr(pos, n);
		pos += n;
		table.push(s);
		return s;
	}

	function doubles(n:Int, little:Bool):Dynamic {
		var a:Array<Dynamic> = [254];
		table.push(a);
		for (_ in 0...n)
			a.push(readDouble(little));
		return a;
	}

	function block(tag:Int, size:Int, stack:Array<Dynamic>):Dynamic {
		var a:Array<Dynamic> = [tag];
		if (size == 0)
			return a;
		if (tag == 248) // an object, or an exception constructor: a fresh id once read
			objects.push(a);
		for (_ in 0...size)
			a.push(0);
		table.push(a);
		stack.push(a);
		stack.push(1);
		return a;
	}

	function custom(id:String):Dynamic {
		var v:Dynamic = switch id {
			case "_j":
				var hi = u32();
				var lo = u32();
				Prims.box64(haxe.Int64.make(hi, lo));
			case "_i":
				u32();
			case "_n":
				var k = u8();
				if (k == 1) u32() else {
					u32();
					u32();
				}
			case "_bigarr02":
				readBigarray();
			case _:
				Prims.failwith("input_value: unknown custom block identifier");
		}
		table.push(v);
		return v;
	}

	function readBigarray():Ba {
		var nd = u32(), flags = u32();
		var dims = [];
		for (_ in 0...nd) {
			var d = u16();
			if (d == 0xFFFF) {
				u32();
				d = u32();
			}
			dims.push(d);
		}
		var a = Ba.create(flags & 0xFF, (flags & 0x100) != 0 ? Ba.FORTRAN_LAYOUT : Ba.C_LAYOUT, dims);
		var n = 1;
		for (d in dims)
			n *= d;
		inline function s16(x:Int):Int
			return firrt.Fir.asr32(firrt.Fir.lsl32(x, 16), 16);
		function f64():Float {
			var hi = u32();
			return haxe.io.FPHelper.i64ToDouble(u32(), hi);
		}
		for (i in 0...n)
			a.data[a.offset + i] = switch a.kind {
				case Ba.INT8_SIGNED: (firrt.Fir.asr32(firrt.Fir.lsl32(u8(), 24), 24) : firrt.OInt);
				case Ba.INT8_UNSIGNED | Ba.CHAR: (u8() : firrt.OInt);
				case Ba.INT16_SIGNED: (s16(u16()) : firrt.OInt);
				case Ba.INT16_UNSIGNED: (u16() : firrt.OInt);
				case Ba.FLOAT16: Ba.halfOfBits(u16());
				case Ba.INT32: u32();
				case Ba.FLOAT32: haxe.io.FPHelper.i32ToFloat(u32());
				case Ba.COMPLEX32:
					var re = haxe.io.FPHelper.i32ToFloat(u32());
					([254, re, haxe.io.FPHelper.i32ToFloat(u32())] : Array<Dynamic>);
				case Ba.FLOAT64: f64();
				case Ba.INT64:
					var hi = u32();
					Prims.box64(haxe.Int64.make(hi, u32()));
				case Ba.COMPLEX64:
					var re = f64();
					([254, re, f64()] : Array<Dynamic>);
				case _: 0;
			};
		if (a.kind == Ba.INT || a.kind == Ba.NATIVEINT) {
			// after a flag: 8 bytes each, or 4
			var wide = u8() == 1;
			for (i in 0...n) {
				var hi = wide ? u32() : 0;
				var lo = u32();
				if (a.kind == Ba.INT)
					a.data[a.offset + i] = wide ? firrt.Fir.ofHalves(hi, lo) : (lo : firrt.OInt);
				else
					a.data[a.offset + i] = lo;
			}
		}
		return a;
	}

	function item(stack:Array<Dynamic>):Dynamic {
		var code = u8();
		if (code >= PREFIX_SMALL_BLOCK)
			return block(code & 0xF, (code >> 4) & 7, stack);
		if (code >= PREFIX_SMALL_INT)
			return (code & 0x3F : firrt.OInt);
		if (code >= PREFIX_SMALL_STRING)
			return readString(code & 0x1F);
		return switch code {
			case CODE_INT8: (firrt.Fir.asr32(firrt.Fir.lsl32(u8(), 24), 24) : firrt.OInt);
			case CODE_INT16: (firrt.Fir.asr32(firrt.Fir.lsl32(u16(), 16), 16) : firrt.OInt);
			case CODE_INT32: (u32() : firrt.OInt);
			case CODE_INT64:
				var hi = u32();
				firrt.Fir.ofHalves(hi, u32());
			case CODE_SHARED8: table[table.length - u8()];
			case CODE_SHARED16: table[table.length - u16()];
			case CODE_SHARED32: table[table.length - u32()];
			case CODE_SHARED64:
				u32();
				table[table.length - u32()];
			case CODE_BLOCK32:
				var h = u32();
				block(h & 0xFF, h >>> 10, stack);
			case CODE_BLOCK64:
				var hi = u32();
				var lo = u32();
				block(lo & 0xFF, (lo >>> 10) | firrt.Fir.lsl32(hi, 22), stack);
			case CODE_STRING8: readString(u8());
			case CODE_STRING32: readString(u32());
			case CODE_STRING64:
				u32();
				readString(u32());
			case CODE_DOUBLE_BIG | CODE_DOUBLE_LITTLE:
				var f = readDouble(code == CODE_DOUBLE_LITTLE);
				table.push(f);
				f;
			case CODE_DOUBLE_ARRAY8_BIG | CODE_DOUBLE_ARRAY8_LITTLE: doubles(u8(), code == CODE_DOUBLE_ARRAY8_LITTLE);
			case CODE_DOUBLE_ARRAY32_BIG | CODE_DOUBLE_ARRAY32_LITTLE: doubles(u32(), code == CODE_DOUBLE_ARRAY32_LITTLE);
			case CODE_DOUBLE_ARRAY64_BIG | CODE_DOUBLE_ARRAY64_LITTLE:
				u32();
				doubles(u32(), code == CODE_DOUBLE_ARRAY64_LITTLE);
			case CODE_CUSTOM | CODE_CUSTOM_LEN | CODE_CUSTOM_FIXED:
				var id = new StringBuf();
				var c = u8();
				while (c != 0) {
					id.addChar(c);
					c = u8();
				}
				if (code == CODE_CUSTOM_LEN) {
					u32();
					u32();
					u32();
				}
				custom(id.toString());
			case CODE_CODEPOINTER | CODE_INFIXPOINTER:
				Prims.failwith("input_value: functional value");
			case _:
				Prims.failwith("input_value: ill-formed message");
		}
	}

	/** the length of the header at pos, and of the data after it **/
	public static function header(s:String, pos:Int):{header:Int, data:Int} {
		var r = new Marshal(false);
		r.reader(s, pos);
		var magic = r.u32();
		if (magic == MAGIC_SMALL)
			return {header: 20, data: r.u32()};
		if (magic == MAGIC_BIG) {
			r.u32();
			r.u32();
			return {header: 32, data: r.u32()};
		}
		return Prims.failwith("input_value: bad object");
	}

	/** the value marshalled at pos **/
	public static function deserialize(s:String, pos:Int):Dynamic {
		var h = header(s, pos);
		if (pos + h.header + h.data > s.length)
			Prims.failwith("input_value: truncated object");
		var r = new Marshal(false);
		r.reader(s, pos + h.header);
		r.table = [];
		var stack:Array<Dynamic> = [];
		var v = r.item(stack);
		while (stack.length > 0) {
			var i:Int = stack.pop();
			var a:Array<Dynamic> = stack[stack.length - 1];
			if (i >= a.length) {
				stack.pop();
				continue;
			}
			stack.push(i + 1);
			a[i] = r.item(stack);
		}
		for (o in r.objects)
			Prims.caml_set_oo_id(o);
		return v;
	}
}
