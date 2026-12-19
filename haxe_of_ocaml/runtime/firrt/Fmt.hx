package firrt;

import haxe.io.FPHelper;

/** printf-style float formatting (%e %f %g %h), from the exact decimal value of a double, rounded
	half to even as C does: every target prints alike. **/
class Fmt {
	/** f (finite, > 0) exactly: its decimal digits, and the power of ten of the first one **/
	static function exact(f:Float):{d:String, e:Int} {
		var bits = FPHelper.doubleToI64(f);
		var hi = bits.high, lo = bits.low;
		var be = (hi >>> 20) & 0x7FF;
		var mhi = hi & 0xFFFFF;
		if (be != 0)
			mhi |= 0x100000;
		var e2 = (be == 0 ? 1 : be) - 1075;
		// a decimal number, its least significant digit first
		var n = [0];
		function mulAdd(k:Int, add:Int) {
			var carry = add;
			for (i in 0...n.length) {
				var x = n[i] * k + carry;
				n[i] = x % 10;
				carry = Std.int(x / 10);
			}
			while (carry > 0) {
				n.push(carry % 10);
				carry = Std.int(carry / 10);
			}
		}
		for (i in 0...21)
			mulAdd(2, (mhi >>> (20 - i)) & 1);
		for (i in 0...32)
			mulAdd(2, (lo >>> (31 - i)) & 1);
		var point = 0; // the value is n / 10^point
		if (e2 >= 0)
			for (i in 0...e2)
				mulAdd(2, 0);
		else {
			for (i in 0...-e2)
				mulAdd(5, 0);
			point = -e2;
		}
		var top = n.length - 1;
		while (top > 0 && n[top] == 0)
			top--;
		var b = new StringBuf();
		var i = top;
		while (i >= 0)
			b.add(n[i--]);
		return {d: b.toString(), e: top - point};
	}

	/** digits d (of value d.ddd * 10^e) rounded to n >= 1 digits, half to even **/
	static function round(d:String, e:Int, n:Int):{d:String, e:Int} {
		if (d.length <= n) {
			while (d.length < n)
				d += "0";
			return {d: d, e: e};
		}
		var keep = d.substr(0, n), rest = d.substr(n);
		var first = rest.charCodeAt(0) - "0".code;
		var up = first > 5 || (first == 5 && (~/[1-9]/.match(rest.substr(1)) || (keep.charCodeAt(n - 1) - "0".code) % 2 == 1));
		if (!up)
			return {d: keep, e: e};
		var cs = [for (i in 0...n) keep.charCodeAt(i) - "0".code];
		var i = n - 1;
		while (i >= 0 && cs[i] == 9)
			cs[i--] = 0;
		if (i < 0) {
			cs.unshift(1);
			cs.pop();
			e++;
		} else
			cs[i]++;
		return {d: cs.join(""), e: e};
	}

	/** f (> 0) to n significant digits, as d.ddd * 10^e **/
	static function sig(f:Float, n:Int):{d:String, e:Int} {
		var x = exact(f);
		return round(x.d, x.e, n);
	}

	static function special(f:Float, upper:Bool):String {
		var s = Math.isNaN(f) ? "nan" : (f > 0 ? "inf" : "-inf");
		return upper ? s.toUpperCase() : s;
	}

	static function expStr(e:Int):String {
		var a = e < 0 ? -e : e;
		return (e < 0 ? "-" : "+") + (a < 10 ? "0" : "") + a;
	}

	static function negative(f:Float):Bool
		return f < 0 || (f == 0 && Fir.fdiv(1, f) < 0);

	public static function e(f:Float, prec:Int, alt:Bool, upper:Bool):String {
		if (!Math.isFinite(f))
			return special(f, upper);
		var neg = negative(f);
		f = Math.abs(f);
		var d, ex;
		if (f == 0) {
			d = "0";
			for (i in 0...prec)
				d += "0";
			ex = 0;
		} else {
			var s = sig(f, prec + 1);
			d = s.d;
			ex = s.e;
		}
		var m = d.substr(0, 1) + (prec > 0 || alt ? "." : "") + d.substr(1);
		return (neg ? "-" : "") + m + (upper ? "E" : "e") + expStr(ex);
	}

	public static function f(f:Float, prec:Int, alt:Bool):String {
		if (!Math.isFinite(f))
			return special(f, false);
		var neg = negative(f);
		f = Math.abs(f);
		// ds: the digits of f * 10^prec, rounded to a whole number
		var ds = "0";
		if (f != 0) {
			var x = exact(f);
			// a leading 0 takes a carry, and makes a rounding to no digits one to a single digit
			var n = x.e + 1 + prec;
			if (n >= 0) {
				var r = round("0" + x.d, x.e + 1, n + 1);
				ds = r.d;
				var z = 0;
				while (z < ds.length - 1 && ds.charCodeAt(z) == "0".code)
					z++;
				ds = ds.substr(z);
			}
		}
		while (ds.length < prec + 1)
			ds = "0" + ds;
		var ip = ds.substr(0, ds.length - prec), fp = ds.substr(ds.length - prec);
		return (neg ? "-" : "") + ip + (prec > 0 || alt ? "." : "") + fp;
	}

	public static function g(f:Float, prec:Int, alt:Bool, upper:Bool):String {
		if (!Math.isFinite(f))
			return special(f, upper);
		if (prec == 0)
			prec = 1;
		var neg = negative(f);
		var a = Math.abs(f);
		var x = a == 0 ? 0 : sig(a, prec).e;
		var s:String;
		if (x < -4 || x >= prec) {
			s = e(a, prec - 1, alt, upper);
			if (!alt) {
				var k = s.indexOf(upper ? "E" : "e");
				s = trimZeros(s.substr(0, k)) + s.substr(k);
			}
		} else {
			s = Fmt.f(a, prec - 1 - x, alt);
			if (!alt)
				s = trimZeros(s);
		}
		return (neg ? "-" : "") + s;
	}

	/** %h: hexadecimal, as 0x1.8p+0; [prec] hex digits after the point, or as many as needed if < 0 **/
	public static function h(f:Float, prec:Int, upper:Bool):String {
		var neg = negative(f);
		var s:String;
		if (Math.isNaN(f))
			s = "nan";
		else if (!Math.isFinite(f))
			s = "infinity";
		else {
			var bits = FPHelper.doubleToI64(Math.abs(f));
			var hi = bits.high, lo = bits.low;
			var be = (hi >>> 20) & 0x7FF;
			// the 52 bits of the fraction as 13 hex digits
			var ds = [for (i in 0...5) (hi >>> (16 - 4 * i)) & 0xF].concat([for (i in 0...8) (lo >>> (28 - 4 * i)) & 0xF]);
			var lead = be == 0 ? 0 : 1;
			var ex = f == 0 ? 0 : (be == 0 ? -1022 : be - 1023);
			if (prec >= 0 && prec < 13) {
				// round half to even on the dropped digits
				var rest = ds.slice(prec);
				var last = prec == 0 ? lead : ds[prec - 1];
				var up = rest[0] > 8 || (rest[0] == 8 && (rest.slice(1).filter(d -> d != 0).length > 0 || last % 2 == 1));
				ds = ds.slice(0, prec);
				if (up) {
					var i = prec - 1;
					while (i >= 0 && ds[i] == 15)
						ds[i--] = 0;
					if (i < 0)
						lead++;
					else
						ds[i]++;
				}
			} else {
				while (ds.length > 0 && ds[ds.length - 1] == 0)
					ds.pop();
				if (prec > 13)
					while (ds.length < prec)
						ds.push(0);
			}
			var hex = "0123456789abcdef";
			var frac = [for (d in ds) hex.charAt(d)].join("");
			s = "0x" + lead + (frac.length > 0 ? "." + frac : "") + "p" + (ex < 0 ? "" : "+") + ex;
		}
		if (upper)
			s = s.toUpperCase();
		return (neg ? "-" : "") + s;
	}

	static function trimZeros(s:String):String {
		if (s.indexOf(".") < 0)
			return s;
		var i = s.length;
		while (i > 0 && s.charAt(i - 1) == "0")
			i--;
		if (i > 0 && s.charAt(i - 1) == ".")
			i--;
		return s.substr(0, i);
	}
}
