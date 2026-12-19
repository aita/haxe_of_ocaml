package hxir;

/**
	Runtime of HXIR intrinsics. Every HXIR `intrinsic` is lowered to a static call here,
	so differences between targets are handled in this one place.
**/
@:keep
class Rt {
	public static function println(s:String):Void {
		#if js
		js.Syntax.code("console.log({0})", s);
		#elseif sys
		Sys.println(s);
		#else
		trace(s);
		#end
	}

	public static function intToString(i:Int):String
		return Std.string(i);

	public static function charToString(c:Int):String
		return String.fromCharCode(c);

	public static function stringCharAt(s:String, i:Int):Int
		return StringTools.fastCodeAt(s, i);

	public static function boolToString(b:Bool):String
		return b ? "true" : "false";

	public static function intToFloat(i:Int):Float
		return i;

	public static function floatToInt(f:Float):Int
		return Std.int(f);

	public static function intDiv(a:Int, b:Int):Int
		return Std.int(a / b);

	public static function stringLength(s:String):Int
		return s.length;

	/** Profile floatToString = host: the target's own printing (Haxe's Std.string). **/
	public static function hostFloatToString(f:Float):String
		return Std.string(f);

	/** Canonical form: the shortest round-trip representation; integral values get ".0". **/
	public static function floatToString(f:Float):String {
		var s:String = #if js js.Syntax.code("String({0})", f); #elseif python python.Syntax.code("repr({0})", f); #elseif php php.Syntax.code("json_encode({0})", f); #else shortest(f); #end
		if (s.indexOf(".") < 0 && s.indexOf("e") < 0 && s.indexOf("N") < 0 && s.indexOf("n") < 0)
			s += ".0";
		return s;
	}

	static function shortest(f:Float):String {
		for (p in 1...18) {
			var s = toPrecision(f, p);
			if (Std.parseFloat(s) == f)
				return s;
		}
		return Std.string(f);
	}

	static function toPrecision(f:Float, p:Int):String {
		if (f == 0)
			return "0";
		var neg = f < 0;
		if (neg)
			f = -f;
		var e = Math.floor(Math.log(f) / Math.log(10));
		var scaled = Math.fround(f / Math.pow(10, e - p + 1));
		if (scaled >= Math.pow(10, p)) {
			e++;
			scaled = Math.fround(f / Math.pow(10, e - p + 1));
		}
		var digits = Std.string(scaled);
		if (digits.indexOf(".") >= 0)
			digits = digits.substr(0, digits.indexOf("."));
		var s = if (e >= 0 && e < p) digits.substr(0, e + 1) + (e + 1 < digits.length ? "." + digits.substr(e + 1) : "") else if (e < 0 && e > -5)
			"0." + StringTools.lpad("", "0", -e - 1) + digits
		else
			digits.charAt(0) + (digits.length > 1 ? "." + digits.substr(1) : "") + "e" + (e > 0 ? "+" : "") + e;
		if (s.indexOf(".") >= 0 && s.indexOf("e") < 0) {
			while (s.charAt(s.length - 1) == "0")
				s = s.substr(0, s.length - 1);
			if (s.charAt(s.length - 1) == ".")
				s = s.substr(0, s.length - 1);
		}
		return (neg ? "-" : "") + s;
	}
}
