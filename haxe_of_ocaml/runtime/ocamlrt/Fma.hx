package ocamlrt;

/**
	fma(a, b, c) = a * b + c rounded once: computed exactly on naturals of 16-bit limbs (least
	significant first), then rounded to nearest, ties to even.
**/
class Fma {
	public static function fma(a:Float, b:Float, c:Float):Float {
		if (Math.isFinite(a) && Math.isFinite(b) && !Math.isFinite(c))
			return c; // the exact product is finite, even where a * b overflows
		if (!Math.isFinite(a) || !Math.isFinite(b) || !Math.isFinite(c) || a == 0 || b == 0 || c == 0)
			return a * b + c;
		var x = decompose(a), y = decompose(b), z = decompose(c);
		var pe = x.e + y.e, pneg = x.neg != y.neg;
		var e = pe < z.e ? pe : z.e;
		var p = shl(mul(x.m, y.m), pe - e), q = shl(z.m, z.e - e);
		var neg = pneg, m:Array<Int>;
		if (pneg == z.neg)
			m = add(p, q);
		else switch cmp(p, q) {
			case 0:
				return 0.0;
			case k if (k > 0):
				m = sub(p, q);
			case _:
				m = sub(q, p);
				neg = z.neg;
		}
		// m * 2^e, to 53 bits at 2^ulp
		var ulp = bits(m) + e - 53;
		if (ulp < -1074)
			ulp = -1074;
		var r:Float;
		if (ulp <= e)
			r = toFloat(shl(m, e - ulp));
		else {
			var sh = ulp - e;
			r = toFloat(shr(m, sh));
			if (bit(m, sh - 1) && (anyBelow(m, sh - 1) || r % 2 == 1))
				r += 1;
		}
		r = Prims.ldexp(r, ulp);
		return neg ? -r : r;
	}

	static function decompose(x:Float):{neg:Bool, m:Array<Int>, e:Int} {
		var b = haxe.io.FPHelper.doubleToI64(x);
		var be = (b.high >>> 20) & 0x7FF;
		var hi = (b.high & 0xFFFFF) | (be == 0 ? 0 : 0x100000), lo = b.low;
		return {
			neg: b.high < 0,
			m: trim([lo & 0xFFFF, (lo >>> 16) & 0xFFFF, hi & 0xFFFF, hi >>> 16]),
			e: (be == 0 ? 1 : be) - 1075
		};
	}

	static function trim(a:Array<Int>):Array<Int> {
		while (a.length > 0 && a[a.length - 1] == 0)
			a.pop();
		return a;
	}

	static function mul(a:Array<Int>, b:Array<Int>):Array<Int> {
		var r = [for (_ in 0...a.length + b.length) 0.0];
		for (i in 0...a.length) {
			var carry = 0.0;
			for (j in 0...b.length) {
				var t = r[i + j] + a[i] * 1.0 * b[j] + carry;
				carry = Math.ffloor(t / 65536);
				r[i + j] = t - carry * 65536;
			}
			var k = i + b.length;
			while (carry > 0) {
				var t = r[k] + carry;
				carry = Math.ffloor(t / 65536);
				r[k] = t - carry * 65536;
				k++;
			}
		}
		return trim([for (x in r) Std.int(x)]);
	}

	static function shl(a:Array<Int>, n:Int):Array<Int> {
		var r = [for (_ in 0...(n >> 4)) 0];
		var s = n & 15, carry = 0;
		for (x in a) {
			var v = (x << s) | carry;
			r.push(v & 0xFFFF);
			carry = v >>> 16;
		}
		r.push(carry);
		return trim(r);
	}

	static function shr(a:Array<Int>, n:Int):Array<Int> {
		var r = [];
		var w = n >> 4, s = n & 15;
		for (i in w...a.length) {
			var next = i + 1 < a.length ? a[i + 1] : 0;
			r.push(((a[i] >>> s) | (next << (16 - s))) & 0xFFFF);
		}
		return trim(r);
	}

	static function add(a:Array<Int>, b:Array<Int>):Array<Int> {
		var r = [], carry = 0;
		for (i in 0...(a.length > b.length ? a.length : b.length) + 1) {
			var v = (i < a.length ? a[i] : 0) + (i < b.length ? b[i] : 0) + carry;
			r.push(v & 0xFFFF);
			carry = v >>> 16;
		}
		return trim(r);
	}

	/** a - b, a >= b **/
	static function sub(a:Array<Int>, b:Array<Int>):Array<Int> {
		var r = [], borrow = 0;
		for (i in 0...a.length) {
			var v = a[i] - (i < b.length ? b[i] : 0) - borrow;
			borrow = v < 0 ? 1 : 0;
			r.push(v & 0xFFFF);
		}
		return trim(r);
	}

	static function cmp(a:Array<Int>, b:Array<Int>):Int {
		if (a.length != b.length)
			return a.length - b.length;
		var i = a.length;
		while (i-- > 0)
			if (a[i] != b[i])
				return a[i] - b[i];
		return 0;
	}

	static function bits(a:Array<Int>):Int {
		if (a.length == 0)
			return 0;
		var top = a[a.length - 1], n = 0;
		while (top > 0) {
			top >>>= 1;
			n++;
		}
		return (a.length - 1) * 16 + n;
	}

	static function bit(a:Array<Int>, i:Int):Bool
		return i >= 0 && (i >> 4) < a.length && (a[i >> 4] >>> (i & 15)) & 1 == 1;

	static function anyBelow(a:Array<Int>, i:Int):Bool {
		for (k in 0...i)
			if (bit(a, k))
				return true;
		return false;
	}

	/** exact below 2^53 **/
	static function toFloat(a:Array<Int>):Float {
		var r = 0.0;
		var i = a.length;
		while (i-- > 0)
			r = r * 65536 + a[i];
		return r;
	}
}
