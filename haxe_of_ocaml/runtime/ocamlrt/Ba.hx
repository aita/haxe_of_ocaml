package ocamlrt;

/**
	A Bigarray: its kind and layout (as Bigarray numbers them), its dimensions, and its elements,
	from `offset` in `data`, which a sub-array or a slice shares. Elements are kept as Fir values:
	ints, floats, int64s (Prims.box64), float blocks [254, re, im] for complex numbers.
**/
class Ba {
	public static inline var FLOAT32 = 0;
	public static inline var FLOAT64 = 1;
	public static inline var INT8_SIGNED = 2;
	public static inline var INT8_UNSIGNED = 3;
	public static inline var INT16_SIGNED = 4;
	public static inline var INT16_UNSIGNED = 5;
	public static inline var INT32 = 6;
	public static inline var INT64 = 7;
	public static inline var INT = 8;
	public static inline var NATIVEINT = 9;
	public static inline var COMPLEX32 = 10;
	public static inline var COMPLEX64 = 11;
	public static inline var CHAR = 12;
	public static inline var FLOAT16 = 13;

	public static inline var C_LAYOUT = 0;
	public static inline var FORTRAN_LAYOUT = 1;

	public var kind:Int;
	public var layout:Int;
	public var dims:Array<Int>;
	public var data:Array<Dynamic>;
	public var offset:Int;

	/** as caml_ba_compare: the dimensions, the number of them first, then the elements **/
	public static function compare(a:Ba, b:Ba, total:Bool):Int {
		if (a.dims.length != b.dims.length)
			return a.dims.length < b.dims.length ? -1 : 1;
		var n = 1;
		for (i in 0...a.dims.length) {
			if (a.dims[i] != b.dims[i])
				return a.dims[i] < b.dims[i] ? -1 : 1;
			n *= a.dims[i];
		}
		for (i in 0...n) {
			var c = Prims.cmp(a.data[a.offset + i], b.data[b.offset + i], total);
			if (c != 0)
				return c;
		}
		return 0;
	}

	public function new(kind:Int, layout:Int, dims:Array<Int>, data:Array<Dynamic>, offset:Int) {
		this.kind = kind;
		this.layout = layout;
		this.dims = dims;
		this.data = data;
		this.offset = offset;
	}

	public static function size(dims:Array<Int>):Int {
		var n = 1;
		for (d in dims)
			n *= d;
		return n;
	}

	public static function zero(kind:Int):Dynamic {
		return switch kind {
			case FLOAT32 | FLOAT64 | FLOAT16: 0.0;
			case INT64: Prims.box64(haxe.Int64.make(0, 0));
			case COMPLEX32 | COMPLEX64: ([254, 0.0, 0.0] : Array<Dynamic>);
			case INT32 | NATIVEINT: 0;
			case _: (0 : firrt.OInt);
		}
	}

	public static function create(kind:Int, layout:Int, dims:Array<Int>):Ba {
		for (d in dims)
			if (d < 0)
				Prims.invalidArg("Bigarray.create: negative dimension");
		var z = zero(kind);
		var n = size(dims);
		var data:Array<Dynamic> = [];
		if (kind == COMPLEX32 || kind == COMPLEX64)
			for (_ in 0...n)
				data.push(([254, 0.0, 0.0] : Array<Dynamic>));
		else
			for (_ in 0...n)
				data.push(z);
		return new Ba(kind, layout, dims, data, 0);
	}

	public inline function length():Int
		return size(dims);

	/** the position in data of the element at these indices; out of bounds, Invalid_argument **/
	public function index(idx:Array<Int>):Int {
		if (idx.length != dims.length)
			Prims.invalidArg("Bigarray.get/set: wrong number of indices");
		var ofs = 0;
		if (layout == C_LAYOUT) {
			for (i in 0...dims.length) {
				var x = idx[i];
				if (x < 0 || x >= dims[i])
					Prims.invalidArg("index out of bounds");
				ofs = ofs * dims[i] + x;
			}
		} else {
			var i = dims.length - 1;
			while (i >= 0) {
				var x = idx[i];
				if (x < 1 || x > dims[i])
					Prims.invalidArg("index out of bounds");
				ofs = ofs * dims[i] + (x - 1);
				i--;
			}
		}
		return offset + ofs;
	}

	/** a value as the kind keeps it **/
	public function norm(v:Dynamic):Dynamic {
		return switch kind {
			case INT8_SIGNED: (firrt.Fir.asr32(firrt.Fir.lsl32(v, 24), 24) : firrt.OInt);
			case INT8_UNSIGNED | CHAR: ((v : Int) & 0xFF : firrt.OInt);
			case INT16_SIGNED: (firrt.Fir.asr32(firrt.Fir.lsl32(v, 16), 16) : firrt.OInt);
			case INT16_UNSIGNED: ((v : Int) & 0xFFFF : firrt.OInt);
			case FLOAT32: Prims.f32(v);
			case FLOAT16: half(v);
			case COMPLEX32:
				var c:Array<Dynamic> = v;
				([254, Prims.f32(c[1]), Prims.f32(c[2])] : Array<Dynamic>);
			case COMPLEX64:
				var c:Array<Dynamic> = v;
				([254, c[1], c[2]] : Array<Dynamic>);
			case _: v;
		}
	}

	/** an element as OCaml sees it: a complex number is a fresh record **/
	public function out(v:Dynamic):Dynamic {
		return switch kind {
			case COMPLEX32 | COMPLEX64: (v : Array<Dynamic>).copy();
			case _: v;
		}
	}

	/** f rounded to a half-precision float, to nearest, ties to even **/
	static function half(f:Float):Float {
		if (Math.isNaN(f) || f == 0 || !Math.isFinite(f))
			return f;
		var a = Math.abs(f);
		if (a >= 65520)
			return f > 0 ? Math.POSITIVE_INFINITY : Math.NEGATIVE_INFINITY;
		var e = Math.floor(Math.log(a) / Math.log(2));
		if (Math.pow(2, e) > a)
			e--;
		if (Math.pow(2, e + 1) <= a)
			e++;
		if (e < -14)
			e = -14;
		var q = Math.pow(2, e - 10);
		var r = a / q;
		var fl = Math.ffloor(r);
		var d = r - fl;
		var n = d > 0.5 ? fl + 1 : (d < 0.5 ? fl : (fl % 2 == 0 ? fl : fl + 1));
		var x = n * q;
		return f < 0 ? -x : x;
	}

	/** the bits of a half-precision float (h one already) **/
	public static function halfBits(h:Float):Int {
		if (Math.isNaN(h))
			return 0x7E00;
		var sign = haxe.io.FPHelper.doubleToI64(h).high < 0 ? 0x8000 : 0;
		var a = Math.abs(h);
		if (a == 0)
			return sign;
		if (!Math.isFinite(a))
			return sign | 0x7C00;
		if (a < 6.103515625e-05) // 2^-14: subnormal, in units of 2^-24
			return sign | Std.int(a * 16777216);
		var fe:Int = Prims.caml_frexp_float(a)[2];
		var e = fe - 1; // a = 1.m * 2^e
		return sign | ((e + 15) << 10) | Std.int((a / Math.pow(2, e) - 1) * 1024);
	}

	public static function halfOfBits(x:Int):Float {
		var sign = (x & 0x8000) != 0 ? -1.0 : 1.0, e = (x >> 10) & 0x1F, m = x & 0x3FF;
		if (e == 0x1F)
			return m == 0 ? sign * Math.POSITIVE_INFINITY : Math.NaN;
		if (e == 0)
			return sign * m * Math.pow(2, -24);
		return sign * (1 + m / 1024) * Math.pow(2, e - 15);
	}

	public function get(idx:Array<Int>):Dynamic
		return out(data[index(idx)]);

	public function set(idx:Array<Int>, v:Dynamic):Void
		data[index(idx)] = norm(v);

	/** the bytes of a char or int8 array, for the 16, 32 and 64 bit accesses **/
	public function byte(i:Int):Int {
		if (i < 0 || i >= length())
			Prims.invalidArg("index out of bounds");
		return (data[offset + i] : Int) & 0xFF;
	}

	public function setByte(i:Int, b:Int):Void {
		if (i < 0 || i >= length())
			Prims.invalidArg("index out of bounds");
		data[offset + i] = norm(b & 0xFF);
	}

	/** a sub-array along the first dimension (C) or the last (Fortran) **/
	public function sub(ofs:Int, len:Int):Ba {
		if (dims.length == 0)
			Prims.invalidArg("Bigarray.sub: bad sub-array");
		var nd = dims.copy();
		var mul = 1;
		var start:Int;
		if (layout == C_LAYOUT) {
			for (i in 1...dims.length)
				mul *= dims[i];
			start = ofs;
			if (ofs < 0 || len < 0 || ofs + len > dims[0])
				Prims.invalidArg("Bigarray.sub: bad sub-array");
			nd[0] = len;
		} else {
			for (i in 0...dims.length - 1)
				mul *= dims[i];
			start = ofs - 1;
			if (start < 0 || len < 0 || start + len > dims[dims.length - 1])
				Prims.invalidArg("Bigarray.sub: bad sub-array");
			nd[dims.length - 1] = len;
		}
		return new Ba(kind, layout, nd, data, offset + start * mul);
	}

	/** the sub-array where the first (C) or last (Fortran) indices are these **/
	public function slice(idx:Array<Int>):Ba {
		var n = idx.length;
		if (n > dims.length)
			Prims.invalidArg("Bigarray.slice: too many indices");
		var full:Array<Int> = [];
		var rest:Array<Int>;
		if (layout == C_LAYOUT) {
			full = idx.concat([for (_ in n...dims.length) 0]);
			rest = dims.slice(n);
		} else {
			full = [for (_ in 0...dims.length - n) 1].concat(idx);
			rest = dims.slice(0, dims.length - n);
		}
		return new Ba(kind, layout, rest, data, index(full));
	}
}
