package ocamlrt;

import firrt.Fir;

/**
	An effect handler's computation (OCaml's fiber, Effect's stack). The code is in
	continuation-passing style, so a computation is where it goes on (`k`) and the exception
	handlers it has pushed on firrt.Fir's handler stack: performing an effect takes them off, and
	resuming puts them back.
**/
class Fiber {
	public var retc:Dynamic;
	public var exnc:Dynamic;
	public var effc:Dynamic;

	/** where the handler's result goes: the continuation of the runstack or resume running it **/
	public var parentK:Dynamic = null;

	/** while it runs: where its handlers start on the handler stack, and the run it is in **/
	public var base = 0;

	public var run = 0;

	/** while it is suspended: where it goes on, and its handlers **/
	public var k:Dynamic = null;

	public var saved:Array<Dynamic> = null;

	/** the continuation of the computation itself, and its exception handler (the bottom one) **/
	public final onReturn:Dynamic;

	public final onRaise:Dynamic;

	public function new(retc:Dynamic, exnc:Dynamic, effc:Dynamic) {
		this.retc = retc;
		this.exnc = exnc;
		this.effc = effc;
		onReturn = function(v:Dynamic):Dynamic {
			Fir.popHandler();
			Effects.fibers.pop();
			return Fir.app1(this.retc, v, parentK);
		}
		onRaise = function(e:Dynamic):Dynamic {
			Effects.fibers.pop();
			return Fir.app1(this.exnc, e, parentK);
		}
	}

	public function enter(parentK:Dynamic, handlers:Array<Dynamic>):Void {
		this.parentK = parentK;
		base = Fir.handlerCount();
		run = Fir.runs;
		Fir.putHandlers(handlers);
		Effects.fibers.push(this);
	}

	public function suspend(k:Dynamic):Void {
		Effects.fibers.pop();
		this.k = k;
		saved = Fir.takeHandlers(base);
	}
}

/**
	OCaml 5's effects. A continuation is a block of tag 245 holding the computations it resumes,
	innermost first (0 once it is used), as Effect's code reads it.
**/
class Effects {
	public static final fibers:Array<Fiber> = [];

	/** the innermost handler, unless it is outside the run going on (the runtime called back) **/
	static function current():Fiber {
		var f = fibers.length == 0 ? null : fibers[fibers.length - 1];
		return f != null && f.run == Fir.runs ? f : null;
	}

	/** Callback.register_exception gives the constructor; without Effect's code, the program ends as fiber.c's **/
	static function unhandled(eff:Dynamic):Dynamic
		return [0, exn("Effect.Unhandled"), eff];

	static function exn(name:String):Dynamic {
		var e = Prims.named.get(name);
		if (e == null)
			Prims.fatalError("exception " + name);
		return e;
	}

	static function resumeAll(fs:Array<Fiber>, k:Dynamic):Void {
		var i = fs.length;
		while (i-- > 0) {
			var f = fs[i];
			f.enter(i == fs.length - 1 ? k : fs[i + 1].k, f.saved);
			f.saved = null;
		}
	}

	static function suspend(f:Fiber, eff:Dynamic, cont:Array<Dynamic>, k:Dynamic):Dynamic {
		f.suspend(k);
		(cont[1] : Array<Fiber>).push(f);
		return Fir.app3(f.effc, eff, cont, 0, f.parentK);
	}

	public static final perform = Fir.clo(1, function(eff:Dynamic, k:Dynamic):Dynamic {
		var f = current();
		if (f == null)
			throw unhandled(eff);
		return suspend(f, eff, [245, [], 0], k);
	});

	/** an effect the handler has no case for goes to the next one, or raises where it was performed **/
	public static final reperform = Fir.clo(3, function(eff:Dynamic, cont:Array<Dynamic>, _:Dynamic, k:Dynamic):Dynamic {
		var f = current();
		if (f != null)
			return suspend(f, eff, cont, k);
		resumeAll(take(cont), k);
		throw unhandled(eff);
	});

	public static final runstack = Fir.clo(3, function(f:Fiber, fn:Dynamic, arg:Dynamic, k:Dynamic):Dynamic {
		f.enter(k, [f.onRaise]);
		return Fir.app1(fn, arg, f.onReturn);
	});

	public static final resume = Fir.clo(4, function(stack:Dynamic, fn:Dynamic, arg:Dynamic, _:Dynamic, k:Dynamic):Dynamic {
		if (!Std.isOfType(stack, Array))
			throw exn("Effect.Continuation_already_resumed");
		var fs:Array<Fiber> = stack;
		resumeAll(fs, k);
		return Fir.app1(fn, arg, fs[0].k);
	});

	public static function take(cont:Array<Dynamic>):Dynamic {
		var fs = cont[1];
		cont[1] = 0;
		return fs;
	}
}
