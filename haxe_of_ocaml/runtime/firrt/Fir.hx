package firrt;

#if (hl || jvm || cpp)
import haxe.Int64;
#end

/** A function of Fir: its arity, and code taking that many arguments and a continuation. **/
class Clo {
	public var arity:Int;
	public var code:Dynamic;

	public function new(arity:Int, code:Dynamic) {
		this.arity = arity;
		this.code = code;
	}
}

/** Thrown to end the program: no handler sees it. **/
class Halt {
	public var code:Int;

	public function new(code:Int)
		this.code = code;
}

/**
	The runtime of programs compiled from Fir (haxe_of_ocaml/fir/firGen.ml).

	Code is in continuation-passing style: a function takes its arguments and a continuation, and
	returns the next step of the program, a function of no arguments, or null at the end. `run`
	takes the steps one after the other. `app*` and `ret` count how deep the target's stack has
	gone since the last step began, and past `LIMIT` return a step instead of going on, so the
	stack goes back to `run`.

	Values: ints (OInt: 63 or 32 bits), floats, strings (one character per byte), bytes (haxe.io.Bytes), and
	blocks: arrays with the tag first. Unit and false are 0, true is 1.
**/
class Fir {
	static inline var LIMIT = #if (python || php) 150 #elseif eval 60 #else 600 #end;

	static var depth = 0;
	static var handlers:Array<Dynamic> = [];

	// running

	public static function main(prog:Dynamic, uncaught:Dynamic->Void):Void {
		#if python
		python.Syntax.code("import sys");
		python.Syntax.code("sys.setrecursionlimit(20000)");
		#end
		var code = 0;
		try {
			run(prog);
		} catch (h:Halt) {
			code = h.code;
		} catch (e:Dynamic) {
			try
				uncaught(e)
			catch (h:Halt)
				code = h.code;
		}
		if (code != 0)
			exit(code);
	}

	public static function exit(code:Int):Void {
		#if js
		js.Syntax.code("process.exitCode = {0}", code);
		#elseif sys
		Sys.exit(code);
		#end
	}

	/** Runs `start` (a function of a continuation) to its end, and gives its value. **/
	public static function run(start:Dynamic):Dynamic {
		var base = handlers.length;
		var result:Dynamic = null;
		var step:Dynamic = function() return start(function(v:Dynamic):Dynamic {
			result = v;
			return null;
		});
		runs++;
		while (true) {
			try {
				while (step != null) {
					depth = 0;
					step = step();
				}
				runs--;
				return result;
			} catch (e:Dynamic) {
				if (handlers.length <= base || Std.isOfType(e, Halt)) {
					runs--;
					throw e;
				}
				var h:Dynamic = handlers.pop();
				step = function() return h(e);
			}
		}
	}

	/** Calls `f` with `args` from the runtime, and gives its result. **/
	public static function call(f:Dynamic, args:Array<Dynamic>):Dynamic
		return run(function(k:Dynamic) return appN(f, args, k));

	public static inline function pushHandler(h:Dynamic):Void
		handlers.push(h);

	public static inline function popHandler():Void
		handlers.pop();

	/** How many runs are going on, one in another: a continuation only goes on in the run it is from. **/
	public static var runs(default, null) = 0;

	public static inline function handlerCount():Int
		return handlers.length;

	/** Takes the handlers from `base` up off the stack, to put them back later (a suspended computation's). **/
	public static function takeHandlers(base:Int):Array<Dynamic>
		return handlers.splice(base, handlers.length - base);

	public static function putHandlers(hs:Array<Dynamic>):Void
		for (h in hs)
			handlers.push(h);

	public static function clo(arity:Int, code:Dynamic):Dynamic
		return new Clo(arity, code);

	public static function ret(k:Dynamic, v:Dynamic):Dynamic {
		if (++depth > LIMIT)
			return function() return k(v);
		return k(v);
	}

	public static function app1(f:Dynamic, a:Dynamic, k:Dynamic):Dynamic {
		if (++depth > LIMIT)
			return function() return app1(f, a, k);
		var c:Clo = f;
		if (c.arity == 1)
			return c.code(a, k);
		return appN(f, [a], k);
	}

	public static function app2(f:Dynamic, a:Dynamic, b:Dynamic, k:Dynamic):Dynamic {
		if (++depth > LIMIT)
			return function() return app2(f, a, b, k);
		var c:Clo = f;
		if (c.arity == 2)
			return c.code(a, b, k);
		return appN(f, [a, b], k);
	}

	public static function app3(f:Dynamic, a:Dynamic, b:Dynamic, c3:Dynamic, k:Dynamic):Dynamic {
		if (++depth > LIMIT)
			return function() return app3(f, a, b, c3, k);
		var c:Clo = f;
		if (c.arity == 3)
			return c.code(a, b, c3, k);
		return appN(f, [a, b, c3], k);
	}

	/** Any number of arguments: a function takes its arity, and gives a function for the rest. **/
	public static function appN(f:Dynamic, args:Array<Dynamic>, k:Dynamic):Dynamic {
		if (++depth > LIMIT)
			return function() return appN(f, args, k);
		var c:Clo = f;
		var n = args.length;
		if (c.arity == n)
			return Reflect.callMethod(null, c.code, args.concat([k]));
		if (c.arity > n) {
			var arity = c.arity - n;
			var partial = new Clo(arity, Reflect.makeVarArgs(function(more:Array<Dynamic>):Dynamic {
				var k2 = more.pop();
				return appN(f, args.concat(more), k2);
			}));
			return ret(k, partial);
		}
		var first = args.slice(0, c.arity), rest = args.slice(c.arity);
		return Reflect.callMethod(null, c.code, first.concat([function(g:Dynamic):Dynamic return appN(g, rest, k)]));
	}

	public static function matchFailure():Dynamic
		throw "Fir: no case matched";

	// ints (OInt): 63 bits where the target has 64-bit integers (Python's have as many as needed),
	// 32 elsewhere, as in js_of_ocaml. int32 and nativeint are 32 bits everywhere: the functions
	// ending in 32 are theirs.

	public static inline var INT_BITS = #if (python || php || lua || hl || jvm || cpp) 63 #else 32 #end;

	/** x, wrapped to 32 bits **/
	public static inline function wrap32(x:Int):Int {
		#if python
		return python.Syntax.code("((({0} + 2147483648) & 4294967295) - 2147483648)", x);
		#elseif js
		return js.Syntax.code("({0} | 0)", x);
		#elseif php
		return php.Syntax.code("((({0} + 2147483648) & 4294967295) - 2147483648)", x);
		#elseif lua
		return lua.Syntax.code("((({0} + 2147483648) & 4294967295) - 2147483648)", x);
		#else
		return x;
		#end
	}

	#if (hl || jvm || cpp)
	/** x, wrapped to an int's bits **/
	public static inline function wrap(x:OInt):OInt
		return (x << 1) >> 1;

	/** the int whose bits are hi, then the 32 of lo **/
	public static inline function ofHalves(hi:Int, lo:Int):OInt
		return wrap(Int64.make(hi, lo));

	/** the 32 bits above the low 32 of an int **/
	public static inline function highHalf(x:OInt):Int
		return (x >> 32).low;

	/** an int as a Haxe Int: its low 32 bits **/
	public static inline function toInt(x:OInt):Int
		return x.low;

	/** whether an int has a Haxe Int's 32 bits **/
	public static inline function fits32(x:OInt):Bool
		return x.high == x.low >> 31;
	#else
	/** x, wrapped to an int's bits **/
	public static inline function wrap(x:Int):Int {
		#if python
		return python.Syntax.code("((({0} + 4611686018427387904) & 9223372036854775807) - 4611686018427387904)", x);
		#elseif php
		return php.Syntax.code("((({0}) << 1) >> 1)", x);
		#elseif lua
		return lua.Syntax.code("((({0}) << 1) // 2)", x);
		#else
		return wrap32(x);
		#end
	}

	/** the int whose bits are hi, then the 32 of lo (hi alone on 32 bits) **/
	public static inline function ofHalves(hi:Int, lo:Int):Int {
		#if python
		return wrap(python.Syntax.code("(({0} << 32) | ({1} & 4294967295))", hi, lo));
		#elseif php
		return wrap(php.Syntax.code("(({0} << 32) | ({1} & 4294967295))", hi, lo));
		#elseif lua
		return wrap(lua.Syntax.code("(({0} << 32) | ({1} & 4294967295))", hi, lo));
		#else
		return lo;
		#end
	}

	/** the 32 bits above the low 32 of an int (its sign on 32 bits) **/
	public static inline function highHalf(x:Int):Int
		return #if (python || php || lua) asr(x, 32) #else x >> 31 #end;

	/** an int as a Haxe Int: its low 32 bits **/
	public static inline function toInt(x:OInt):Int
		return #if (python || php || lua) wrap32(x) #else x #end;

	/** whether an int has a Haxe Int's 32 bits **/
	public static inline function fits32(x:OInt):Bool
		return #if (python || php || lua) wrap32(x) == x #else true #end;
	#end

	/** an int's low 32 bits for a switch on its cases, or [absent], not one of them **/
	public static inline function swInt(x:OInt, absent:Int):Int
		return fits32(x) ? toInt(x) : absent;

	/** whether v is a float, as opposed to an int (on JS an integral float other than -0 reads as an int,
		and Std.isOfType says so on the JVM too) **/
	public static function isFloat(v:Dynamic):Bool {
		#if python
		return python.Syntax.code("isinstance({0}, float)", v);
		#elseif eval
		return Type.typeof(v) == TFloat;
		#elseif jvm
		return jvm.Jvm.instanceof(v, java.lang.Double.DoubleClass);
		#elseif hl
		return hl.Type.getDynamic(v).kind == HF64;
		#elseif cpp
		return !Int64.isInt64(v) && Std.isOfType(v, Float) && (!Std.isOfType(v, Int) || (v == 0 && 1 / v < 0));
		#elseif php
		return php.Syntax.code("is_float({0})", v);
		#elseif lua
		return lua.Syntax.code("math.type({0}) == 'float'", v) && (!Std.isOfType(v, Int) || (v == 0 && 1 / v < 0));
		#else
		return Std.isOfType(v, Float) && (!Std.isOfType(v, Int) || (v == 0 && 1 / v < 0));
		#end
	}

	public static inline function isInteger(v:Dynamic):Bool {
		#if (jvm || php || hl)
		return isintB(v);
		#elseif cpp
		return Int64.isInt64(v) || Std.isOfType(v, Int) && !isFloat(v);
		#elseif lua
		return lua.Syntax.code("math.type({0}) == 'integer'", v) || Std.isOfType(v, Int) && !isFloat(v);
		#else
		return Std.isOfType(v, Int) && !isFloat(v);
		#end
	}

	public static inline function b2i(b:Bool):OInt
		return b ? 1 : 0;

	/** physical equality, without converting (on JS an array compared with 0 would become a string, on
		the JVM an int); -0.0 and 0.0, two floats, are not the same **/
	public static inline function same(a:Dynamic, b:Dynamic):Bool {
		#if js
		return js.Syntax.code("({0} === {1} && ({0} !== 0 || 1 / {0} === 1 / {1}))", a, b);
		#elseif python
		return a == b && (a != 0 || !Std.isOfType(a, Float)
			|| python.Syntax.code("__import__('math').copysign(1, {0}) == __import__('math').copysign(1, {1})", a, b));
		#elseif (hl || jvm || cpp)
		// an int may be a 32-bit one
		if (isintB(a))
			return isintB(b) && (a : OInt) == (b : OInt);
		return a == b && (!Std.isOfType(a, Float) || (a : Float) != 0 || fdiv(1, a) == fdiv(1, b));
		#else
		return a == b && (!Std.isOfType(a, Float) || (a : Float) != 0 || fdiv(1, a) == fdiv(1, b));
		#end
	}

	/** whether x is 0 (false, unit) **/
	public static inline function isFalse(x:Dynamic):Bool
		return #if (hl || jvm || cpp) isintB(x) && (x : OInt) == 0 #else same(x, 0) #end;

	public static inline function isTrue(x:Dynamic):Bool
		return !isFalse(x);

	public static inline function neg32(a:Int):Int
		return wrap32(-a);

	public static inline function add32(a:Int, b:Int):Int
		return wrap32(a + b);

	public static inline function sub32(a:Int, b:Int):Int
		return wrap32(a - b);

	public static inline function mul32(a:Int, b:Int):Int {
		#if js
		return js.Syntax.code("Math.imul({0}, {1})", a, b);
		#else
		return wrap32(a * b);
		#end
	}

	/** division, truncated; the divisor is not 0 **/
	public static inline function divu32(a:Int, b:Int):Int {
		if (b == -1) // min_int / -1 overflows; Std.int saturates on some targets
			return neg32(a);
		#if python
		return wrap32(python.Syntax.code("int({0} / {1})", a, b));
		#else
		return wrap32(Std.int(a / b));
		#end
	}

	public static inline function modu32(a:Int, b:Int):Int
		return wrap32(a - b * divu32(a, b));

	public static inline function lsl32(a:Int, b:Int):Int
		return wrap32(a << (b & 31));

	public static inline function lsr32(a:Int, b:Int):Int
		return wrap32(a >>> (b & 31));

	public static inline function asr32(a:Int, b:Int):Int
		return a >> (b & 31);

	/** the low [bits] bits of x, signed **/
	public static inline function sext(x:Int, bits:Int):Int
		return asr32(lsl32(x, 32 - bits), 32 - bits);

	#if (python || php || lua)
	public static inline function neg(a:Int):Int
		return wrap(-a);

	public static inline function add(a:Int, b:Int):Int
		return wrap(a + b);

	public static inline function sub(a:Int, b:Int):Int
		return wrap(a - b);

	public static #if php function #else inline function #end mul(a:Int, b:Int):Int {
		#if php
		var r:Dynamic = php.Syntax.code("{0} * {1}", a, b);
		return php.Syntax.code("is_int({0})", r) ? wrap(r) : mulPieces(a, b);
		#else
		return wrap(a * b);
		#end
	}

	#if php
	/** a * b in pieces of 21 bits: PHP gives a float for a product past 64 bits **/
	static function mulPieces(a:Int, b:Int):Int {
		var m = 0x1FFFFF;
		var a0 = a & m, a1 = (a >> 21) & m, a2 = (a >> 42) & m;
		var b0 = b & m, b1 = (b >> 21) & m, b2 = (b >> 42) & m;
		var t1:Int = a0 * b1 + a1 * b0, t2:Int = a0 * b2 + a1 * b1 + a2 * b0;
		return wrap(wrap(a0 * b0 + wrap(t1 << 21)) + wrap(t2 << 42));
	}
	#end

	/** division, truncated; the divisor is not 0 **/
	public static function divu(a:Int, b:Int):Int {
		#if python
		return wrap(python.Syntax.code("(abs({0}) // abs({1}) if ({0} < 0) == ({1} < 0) else -(abs({0}) // abs({1})))", a, b));
		#elseif php
		return wrap(php.Syntax.code("intdiv({0}, {1})", a, b));
		#else
		var q:Int = lua.Syntax.code("{0} // {1}", a, b);
		if (q < 0 && q * b != a)
			q++;
		return wrap(q);
		#end
	}

	public static inline function modu(a:Int, b:Int):Int
		return wrap(a - b * divu(a, b));

	public static inline function land(a:Int, b:Int):Int
		return #if lua lua.Syntax.code("({0} & {1})", a, b) #else a & b #end;

	public static inline function lor(a:Int, b:Int):Int
		return #if lua lua.Syntax.code("({0} | {1})", a, b) #else a | b #end;

	public static inline function lxor(a:Int, b:Int):Int
		return #if lua lua.Syntax.code("({0} ~ {1})", a, b) #else a ^ b #end;

	public static inline function lsl(a:Int, b:Int):Int {
		#if python
		return wrap(python.Syntax.code("({0} << {1})", a, b & 63));
		#elseif php
		return wrap(php.Syntax.code("({0} << {1})", a, b & 63));
		#else
		return wrap(lua.Syntax.code("({0} << {1})", a, b & 63));
		#end
	}

	public static inline function lsr(a:Int, b:Int):Int {
		#if python
		return wrap(python.Syntax.code("(({0} & 9223372036854775807) >> {1})", a, b & 63));
		#elseif php
		return wrap(php.Syntax.code("(({0} & PHP_INT_MAX) >> {1})", a, b & 63));
		#else
		return wrap(lua.Syntax.code("(({0} & 0x7FFFFFFFFFFFFFFF) >> {1})", a, b & 63));
		#end
	}

	public static inline function asr(a:Int, b:Int):Int {
		#if python
		return python.Syntax.code("({0} >> {1})", a, b & 63);
		#elseif php
		return php.Syntax.code("({0} >> {1})", a, b & 63);
		#else
		// Lua's >> is logical; a floor division by a power of 2 is an arithmetic shift
		var n = b & 63;
		if (n > 62)
			n = 62;
		return lua.Syntax.code("({0} // (1 << {1}))", a, n);
		#end
	}
	#elseif (hl || jvm || cpp)
	static var M63:Int64 = Int64.make(0x7FFFFFFF, -1);

	public static inline function neg(a:OInt):OInt
		return wrap(-a);

	public static inline function add(a:OInt, b:OInt):OInt
		return wrap(a + b);

	public static inline function sub(a:OInt, b:OInt):OInt
		return wrap(a - b);

	public static inline function mul(a:OInt, b:OInt):OInt
		return wrap(a * b);

	/** division, truncated; the divisor is not 0 **/
	public static inline function divu(a:OInt, b:OInt):OInt
		return wrap(a / b);

	public static inline function modu(a:OInt, b:OInt):OInt
		return a % b;

	public static inline function land(a:OInt, b:OInt):OInt
		return a & b;

	public static inline function lor(a:OInt, b:OInt):OInt
		return a | b;

	public static inline function lxor(a:OInt, b:OInt):OInt
		return a ^ b;

	public static inline function lsl(a:OInt, b:OInt):OInt
		return wrap(a << (b.low & 63));

	public static inline function lsr(a:OInt, b:OInt):OInt
		return wrap((a & M63) >>> (b.low & 63));

	public static inline function asr(a:OInt, b:OInt):OInt
		return a >> (b.low & 63);
	#else
	public static inline function neg(a:Int):Int
		return neg32(a);

	public static inline function add(a:Int, b:Int):Int
		return add32(a, b);

	public static inline function sub(a:Int, b:Int):Int
		return sub32(a, b);

	public static inline function mul(a:Int, b:Int):Int
		return mul32(a, b);

	public static inline function divu(a:Int, b:Int):Int
		return divu32(a, b);

	public static inline function modu(a:Int, b:Int):Int
		return modu32(a, b);

	public static inline function land(a:Int, b:Int):Int
		return a & b;

	public static inline function lor(a:Int, b:Int):Int
		return a | b;

	public static inline function lxor(a:Int, b:Int):Int
		return a ^ b;

	public static inline function lsl(a:Int, b:Int):Int
		return lsl32(a, b);

	public static inline function lsr(a:Int, b:Int):Int
		return lsr32(a, b);

	public static inline function asr(a:Int, b:Int):Int
		return asr32(a, b);
	#end

	public static inline function offsetint(a:OInt, n:Int):OInt
		return wrap(a + n);

	public static inline function eq(a:Dynamic, b:Dynamic):OInt
		return same(a, b) ? 1 : 0;

	public static inline function ne(a:Dynamic, b:Dynamic):OInt
		return same(a, b) ? 0 : 1;

	public static inline function lt(a:OInt, b:OInt):OInt
		return a < b ? 1 : 0;

	public static inline function gt(a:OInt, b:OInt):OInt
		return a > b ? 1 : 0;

	public static inline function le(a:OInt, b:OInt):OInt
		return a <= b ? 1 : 0;

	public static inline function ge(a:OInt, b:OInt):OInt
		return a >= b ? 1 : 0;

	public static inline function eqB(a:Dynamic, b:Dynamic):Bool
		return same(a, b);

	public static inline function neB(a:Dynamic, b:Dynamic):Bool
		return !same(a, b);

	public static inline function ltB(a:OInt, b:OInt):Bool
		return a < b;

	public static inline function gtB(a:OInt, b:OInt):Bool
		return a > b;

	public static inline function leB(a:OInt, b:OInt):Bool
		return a <= b;

	public static inline function geB(a:OInt, b:OInt):Bool
		return a >= b;

	public static inline function not(a:Dynamic):OInt
		return isFalse(a) ? 1 : 0;

	public static inline function notB(a:Dynamic):Bool
		return isFalse(a);

	public static inline function compareInt(a:OInt, b:OInt):OInt
		return a < b ? -1 : (a > b ? 1 : 0);

	/** x outside 0..limit **/
	public static inline function isout(limit:OInt, x:OInt):OInt
		return isoutB(limit, x) ? 1 : 0;

	public static inline function isoutB(limit:OInt, x:OInt):Bool
		return x < 0 || x > limit;

	public static inline function isint(x:Dynamic):OInt
		return isintB(x) ? 1 : 0;

	/** whether x is an int (on HashLink, the JVM and C++ a 64-bit one; some runtime functions
		give a 32-bit one still) **/
	public static inline function isintB(x:Dynamic):Bool
		#if hl
		return hl.Type.getDynamic(x).kind == HI64 || hl.Type.getDynamic(x).kind == HI32;
		#elseif jvm
		return jvm.Jvm.instanceof(x, java.lang.Long.LongClass) || jvm.Jvm.instanceof(x, java.lang.Integer.IntegerClass);
		#elseif cpp
		return Int64.isInt64(x) || Std.isOfType(x, Int);
		#elseif php
		return php.Syntax.code("is_int({0})", x);
		#elseif lua
		return lua.Syntax.code("math.type({0}) == 'integer'", x) || Std.isOfType(x, Int);
		#else
		return Std.isOfType(x, Int);
		#end

	// floats

	static var zero = 0.0;

	/** -0.0, computed: a constant -0.0 is 0.0 on the JVM (its generator writes dconst_0) **/
	public static function negZero():Float
		return fneg(zero);

	/** -a, but HashLink's JIT computes that as 0 - a, which is 0 for 0 **/
	public static inline function fneg(a:Float):Float
		return a * -1.0;

	public static inline function fabs(a:Float):Float
		return Math.abs(a);

	public static inline function fadd(a:Float, b:Float):Float
		return a + b;

	public static inline function fsub(a:Float, b:Float):Float
		return a - b;

	public static inline function fmul(a:Float, b:Float):Float
		return a * b;

	/**
		A string literal with characters past ASCII or NULs, its NULs written U+0100 (HashLink reads
		a literal up to its first NUL). On Neko a literal is UTF-8, a string here one byte a character.
	**/
	public static function str(s:String):String {
		#if neko
		var b = new StringBuf(), i = 0;
		while (i < s.length) {
			var c = StringTools.fastCodeAt(s, i++);
			if (c >= 0x80)
				c = ((c & 0x1F) << 6) | (StringTools.fastCodeAt(s, i++) & 0x3F);
			b.addChar(c == 0x100 ? 0 : c);
		}
		return b.toString();
		#else
		return s.indexOf("\u{100}") < 0 ? s : s.split("\u{100}").join(String.fromCharCode(0));
		#end
	}

	/** A string as a literal is: on Neko UTF-8 (the subject of a switch on strings past ASCII). **/
	public static #if !neko inline #end function utf8(s:String):String {
		#if neko
		var b = new StringBuf();
		for (i in 0...s.length) {
			var c = StringTools.fastCodeAt(s, i);
			if (c < 0x80)
				b.addChar(c);
			else {
				b.addChar(0xC0 | (c >> 6));
				b.addChar(0x80 | (c & 0x3F));
			}
		}
		return b.toString();
		#else
		return s;
		#end
	}

	public static function fdiv(a:Float, b:Float):Float {
		#if python
		// Python raises on a division by zero
		if (b == 0) {
			var bpos:Bool = python.Syntax.code("__import__('math').copysign(1.0, {0}) > 0", b);
			return Math.isNaN(a) || a == 0 ? Math.NaN : ((a > 0) == bpos ? Math.POSITIVE_INFINITY : Math.NEGATIVE_INFINITY);
		}
		#elseif php
		// PHP 8 raises on a division by zero; its fdiv does not
		return php.Syntax.code("fdiv({0}, {1})", a, b);
		#end
		return a / b;
	}

	public static inline function feq(a:Float, b:Float):Int
		return a == b ? 1 : 0;

	public static inline function fne(a:Float, b:Float):Int
		return a != b ? 1 : 0;

	public static inline function flt(a:Float, b:Float):Int
		return a < b ? 1 : 0;

	public static inline function fgt(a:Float, b:Float):Int
		return a > b ? 1 : 0;

	public static inline function fle(a:Float, b:Float):Int
		return a <= b ? 1 : 0;

	public static inline function fge(a:Float, b:Float):Int
		return a >= b ? 1 : 0;

	public static inline function fnlt(a:Float, b:Float):Int
		return a < b ? 0 : 1;

	public static inline function fngt(a:Float, b:Float):Int
		return a > b ? 0 : 1;

	public static inline function fnle(a:Float, b:Float):Int
		return a <= b ? 0 : 1;

	public static inline function fnge(a:Float, b:Float):Int
		return a >= b ? 0 : 1;

	public static inline function feqB(a:Float, b:Float):Bool
		return a == b;

	public static inline function fneB(a:Float, b:Float):Bool
		return a != b;

	public static inline function fltB(a:Float, b:Float):Bool
		return a < b;

	public static inline function fgtB(a:Float, b:Float):Bool
		return a > b;

	public static inline function fleB(a:Float, b:Float):Bool
		return a <= b;

	public static inline function fgeB(a:Float, b:Float):Bool
		return a >= b;

	public static inline function fnltB(a:Float, b:Float):Bool
		return !(a < b);

	public static inline function fngtB(a:Float, b:Float):Bool
		return !(a > b);

	public static inline function fnleB(a:Float, b:Float):Bool
		return !(a <= b);

	public static inline function fngeB(a:Float, b:Float):Bool
		return !(a >= b);

	public static function intoffloat32(f:Float):Int {
		if (Math.isNaN(f) || f >= 2147483648.0 || f < -2147483648.0)
			return 0;
		return Std.int(f);
	}

	public static function intoffloat(f:Float):OInt {
		#if (hl || jvm || cpp)
		if (Math.isNaN(f) || f >= 9223372036854775807.0 || f <= -9223372036854775807.0)
			return 0;
		// exact: f / 2^32 is, its floor too, and so the rest
		var t = f < 0 ? Math.fceil(f) : Math.ffloor(f);
		var hi = Math.ffloor(t / 4294967296.0);
		var lo = t - hi * 4294967296.0;
		return wrap(Int64.make(Std.int(hi), lo >= 2147483648.0 ? Std.int(lo - 4294967296.0) : Std.int(lo)));
		#elseif (python || php || lua)
		if (Math.isNaN(f) || f >= 9223372036854775807.0 || f <= -9223372036854775807.0)
			return 0;
		#if python
		return wrap(python.Syntax.code("int({0})", f));
		#elseif php
		return wrap(php.Syntax.code("(int){0}", f));
		#else
		return wrap(lua.Syntax.code("math.tointeger({0} >= 0 and math.floor({0}) or math.ceil({0}))", f));
		#end
		#else
		return intoffloat32(f);
		#end
	}

	/** a Float for certain: on eval, (i : Float) stays an Int **/
	public static inline function floatofint(i:OInt):Float
		return #if (hl || jvm || cpp) i.high * 4294967296.0 + (i.low < 0 ? 4294967296.0 + i.low : i.low) #else i * 1.0 #end;

	public static function compareFloat(a:Float, b:Float):Int {
		if (a < b)
			return -1;
		if (a > b)
			return 1;
		if (a == b)
			return 0;
		// nan is equal to itself, and below everything else
		return Math.isNaN(a) ? (Math.isNaN(b) ? 0 : -1) : 1;
	}

	// blocks

	public static inline function tag(b:Dynamic):OInt
		return tagI(b);

	/** a block's tag as a Haxe Int **/
	public static inline function tagI(b:Dynamic):Int
		return (b : Array<Dynamic>)[0];

	public static inline function field(b:Dynamic, i:Int):Dynamic
		return (b : Array<Dynamic>)[i + 1];

	public static inline function setfield(b:Dynamic, v:Dynamic, i:Int):Void
		(b : Array<Dynamic>)[i + 1] = v;

	public static inline function fieldc(b:Dynamic, i:Int):Dynamic
		return (b : Array<Dynamic>)[i + 1];

	public static inline function setfieldc(b:Dynamic, i:Int, v:Dynamic):Void
		(b : Array<Dynamic>)[i + 1] = v;

	public static inline function offsetref(r:Dynamic, n:Int):Void
		(r : Array<Dynamic>)[1] = add((r : Array<Dynamic>)[1], n);

	public static inline function copy(b:Dynamic):Dynamic
		return (b : Array<Dynamic>).copy();

	public static inline function arraylength(a:Dynamic):OInt
		return (a : Array<Dynamic>).length - 1;

	public static inline function arrayget(a:Dynamic, i:OInt):Dynamic
		return (a : Array<Dynamic>)[toInt(i) + 1];

	public static inline function arrayset(a:Dynamic, i:OInt, v:Dynamic):Void
		(a : Array<Dynamic>)[toInt(i) + 1] = v;

	// strings and bytes

	public static inline function strlength(s:Dynamic):OInt
		return (s : String).length;

	public static inline function strget(s:Dynamic, i:OInt):OInt
		return (s : String).charCodeAt(toInt(i));

	public static inline function byteslength(b:Dynamic):OInt
		return (b : haxe.io.Bytes).length;

	public static inline function bytesget(b:Dynamic, i:OInt):OInt
		return (b : haxe.io.Bytes).get(toInt(i));

	public static inline function bytesset(b:Dynamic, i:OInt, c:OInt):Void
		(b : haxe.io.Bytes).set(toInt(i), toInt(c));

	public static function bytesToString(b:Dynamic):String {
		var b:haxe.io.Bytes = b;
		var buf = new StringBuf();
		for (i in 0...b.length)
			buf.addChar(b.get(i));
		return buf.toString();
	}

	public static function bytesOfString(s:Dynamic):Dynamic {
		var s:String = s;
		var b = haxe.io.Bytes.alloc(s.length);
		for (i in 0...s.length)
			b.set(i, s.charCodeAt(i));
		return b;
	}
}
