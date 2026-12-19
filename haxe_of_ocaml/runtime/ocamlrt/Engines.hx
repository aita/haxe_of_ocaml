package ocamlrt;

/**
	The automata of ocamllex and ocamlyacc: OCaml's runtime/lexing.c and runtime/parsing.c. Their
	tables are strings of 16-bit little-endian numbers; the lexbuf, the tables and the parser's
	environment are blocks (field i at index i + 1).
**/
class Engines {
	static inline function short(s:String, n:Int):Int {
		// the tables of memory actions are empty in a lexer without them: they read as 0 (lexing.c
		// reads past the end)
		if (2 * n + 1 >= s.length)
			return 0;
		var v = StringTools.fastCodeAt(s, 2 * n) | (StringTools.fastCodeAt(s, 2 * n + 1) << 8);
		return firrt.Fir.asr32(firrt.Fir.lsl32(v, 16), 16);
	}

	static inline function byte(s:String, n:Int):Int
		return StringTools.fastCodeAt(s, n);

	// lexbuf fields
	static inline var LEX_BUFFER = 2;
	static inline var LEX_BUFFER_LEN = 3;
	static inline var LEX_START_POS = 5;
	static inline var LEX_CURR_POS = 6;
	static inline var LEX_LAST_POS = 7;
	static inline var LEX_LAST_ACTION = 8;
	static inline var LEX_EOF_REACHED = 9;
	static inline var LEX_MEM = 10;

	// lex_tables fields
	static inline var LEX_BASE = 1;
	static inline var LEX_BACKTRK = 2;
	static inline var LEX_DEFAULT = 3;
	static inline var LEX_TRANS = 4;
	static inline var LEX_CHECK = 5;
	static inline var LEX_BASE_CODE = 6;
	static inline var LEX_BACKTRK_CODE = 7;
	static inline var LEX_DEFAULT_CODE = 8;
	static inline var LEX_TRANS_CODE = 9;
	static inline var LEX_CHECK_CODE = 10;
	static inline var LEX_CODE = 11;

	public static function lex(tbl:Array<Dynamic>, startState:Int, lb:Array<Dynamic>, withMem:Bool):Int {
		var state = startState;
		if (state >= 0) {
			lb[LEX_LAST_POS] = lb[LEX_START_POS] = lb[LEX_CURR_POS];
			lb[LEX_LAST_ACTION] = -1;
		} else
			state = -state - 1;
		var code:String = withMem ? tbl[LEX_CODE] : null;
		while (true) {
			var base = short(tbl[LEX_BASE], state);
			if (base < 0) {
				if (withMem)
					runTag(code, short(tbl[LEX_BASE_CODE], state), lb[LEX_MEM]);
				return -base - 1;
			}
			var backtrk = short(tbl[LEX_BACKTRK], state);
			if (backtrk >= 0) {
				if (withMem)
					runTag(code, short(tbl[LEX_BACKTRK_CODE], state), lb[LEX_MEM]);
				lb[LEX_LAST_POS] = lb[LEX_CURR_POS];
				lb[LEX_LAST_ACTION] = backtrk;
			}
			var c:Int;
			var curr:Int = lb[LEX_CURR_POS];
			if (curr >= (lb[LEX_BUFFER_LEN] : Int)) {
				if (firrt.Fir.same(lb[LEX_EOF_REACHED], 0))
					return -state - 1;
				c = 256;
			} else {
				c = (lb[LEX_BUFFER] : haxe.io.Bytes).get(curr);
				lb[LEX_CURR_POS] = curr + 1;
			}
			var pstate = state;
			if (short(tbl[LEX_CHECK], base + c) == state)
				state = short(tbl[LEX_TRANS], base + c);
			else
				state = short(tbl[LEX_DEFAULT], state);
			if (state < 0) {
				lb[LEX_CURR_POS] = lb[LEX_LAST_POS];
				if (firrt.Fir.same(lb[LEX_LAST_ACTION], -1))
					Prims.failwith("lexing: empty token");
				return lb[LEX_LAST_ACTION];
			} else {
				if (withMem) {
					var baseCode = short(tbl[LEX_BASE_CODE], pstate);
					var pc = short(tbl[LEX_CHECK_CODE], baseCode + c) == pstate ? short(tbl[LEX_TRANS_CODE], baseCode + c) : short(tbl[LEX_DEFAULT_CODE],
						pstate);
					if (pc > 0)
						runMem(code, pc, lb[LEX_MEM], lb[LEX_CURR_POS]);
				}
				if (c == 256)
					lb[LEX_EOF_REACHED] = 0;
			}
		}
	}

	static function runMem(code:String, pc:Int, mem:Array<Dynamic>, currPos:Int):Void {
		while (true) {
			var dst = byte(code, pc++);
			if (dst == 0xFF)
				return;
			var src = byte(code, pc++);
			mem[dst + 1] = src == 0xFF ? currPos : mem[src + 1];
		}
	}

	static function runTag(code:String, pc:Int, mem:Array<Dynamic>):Void {
		while (true) {
			var dst = byte(code, pc++);
			if (dst == 0xFF)
				return;
			var src = byte(code, pc++);
			mem[dst + 1] = src == 0xFF ? -1 : mem[src + 1];
		}
	}

	// parse_tables fields
	static inline var TRANSL_CONST = 2;
	static inline var TRANSL_BLOCK = 3;
	static inline var LHS = 4;
	static inline var LEN = 5;
	static inline var DEFRED = 6;
	static inline var DGOTO = 7;
	static inline var SINDEX = 8;
	static inline var RINDEX = 9;
	static inline var GINDEX = 10;
	static inline var TABLESIZE = 11;
	static inline var TABLE = 12;
	static inline var CHECK = 13;

	// parser_env fields
	static inline var S_STACK = 1;
	static inline var V_STACK = 2;
	static inline var SYMB_START_STACK = 3;
	static inline var SYMB_END_STACK = 4;
	static inline var STACKSIZE = 5;
	static inline var STACKBASE = 6;
	static inline var CURR_CHAR = 7;
	static inline var LVAL = 8;
	static inline var SYMB_START = 9;
	static inline var SYMB_END = 10;
	static inline var ASP = 11;
	static inline var RULE_LEN = 12;
	static inline var RULE_NUMBER = 13;
	static inline var SP = 14;
	static inline var STATE = 15;
	static inline var ERRFLAG = 16;

	static inline var ERRCODE = 256;

	// the steps of the automaton, as parsing.c's labels
	static inline var LOOP = 0;
	static inline var TESTSHIFT = 1;
	static inline var RECOVER = 2;
	static inline var SHIFT = 3;
	static inline var SHIFT_RECOVER = 4;
	static inline var PUSH = 5;
	static inline var REDUCE = 6;
	static inline var SEMANTIC_ACTION = 7;

	public static var trace = false;

	public static function parse(t:Array<Dynamic>, env:Array<Dynamic>, cmd:Int, arg:Dynamic):Int {
		var state = 0, sp = 0, errflag = 0, n = 0, n1 = 0, n2 = 0;
		inline function save() {
			env[SP] = sp;
			env[STATE] = state;
			env[ERRFLAG] = errflag;
		}
		inline function restore() {
			sp = env[SP];
			state = env[STATE];
			errflag = env[ERRFLAG];
		}
		inline function tsize():Int
			return t[TABLESIZE];
		inline function sstack():Array<Dynamic>
			return env[S_STACK];
		var step = LOOP;
		switch cmd {
			case 0: // start
				state = 0;
				sp = env[SP];
				errflag = 0;
				step = LOOP;
			case 1: // token read
				restore();
				if (Std.isOfType(arg, Array)) {
					var a:Array<Dynamic> = arg;
					env[CURR_CHAR] = (t[TRANSL_BLOCK] : Array<Dynamic>)[(a[0] : Int) + 1];
					env[LVAL] = a[1];
				} else {
					env[CURR_CHAR] = (t[TRANSL_CONST] : Array<Dynamic>)[(arg : Int) + 1];
					env[LVAL] = 0;
				}
				step = TESTSHIFT;
			case 2: // stacks grown 1
				restore();
				step = PUSH;
			case 3: // stacks grown 2
				restore();
				step = SEMANTIC_ACTION;
			case 4: // semantic action computed
				restore();
				sstack()[sp + 1] = state;
				(env[V_STACK] : Array<Dynamic>)[sp + 1] = arg;
				var asp:Int = env[ASP];
				var ends:Array<Dynamic> = env[SYMB_END_STACK];
				ends[sp + 1] = ends[asp + 1];
				if (sp > asp)
					(env[SYMB_START_STACK] : Array<Dynamic>)[sp + 1] = ends[asp + 1];
				step = LOOP;
			case 5: // error detected
				restore();
				step = RECOVER;
			case _:
				return 1;
		}
		while (true) {
			switch step {
				case LOOP:
					n = short(t[DEFRED], state);
					if (n != 0) {
						step = REDUCE;
						continue;
					}
					if ((env[CURR_CHAR] : Int) >= 0) {
						step = TESTSHIFT;
						continue;
					}
					save();
					return 0; // read token
				case TESTSHIFT:
					var cc:Int = env[CURR_CHAR];
					n1 = short(t[SINDEX], state);
					n2 = n1 + cc;
					if (n1 != 0 && n2 >= 0 && n2 <= tsize() && short(t[CHECK], n2) == cc) {
						step = SHIFT;
						continue;
					}
					n1 = short(t[RINDEX], state);
					n2 = n1 + cc;
					if (n1 != 0 && n2 >= 0 && n2 <= tsize() && short(t[CHECK], n2) == cc) {
						n = short(t[TABLE], n2);
						step = REDUCE;
						continue;
					}
					if (errflag > 0) {
						step = RECOVER;
						continue;
					}
					save();
					return 5; // call the error function
				case RECOVER:
					if (errflag < 3) {
						errflag = 3;
						while (true) {
							var state1:Int = sstack()[sp + 1];
							n1 = short(t[SINDEX], state1);
							n2 = n1 + ERRCODE;
							if (n1 != 0 && n2 >= 0 && n2 <= tsize() && short(t[CHECK], n2) == ERRCODE)
								break;
							if (sp <= (env[STACKBASE] : Int))
								return 1; // raise Parse_error
							sp--;
						}
						step = SHIFT_RECOVER;
					} else {
						if ((env[CURR_CHAR] : Int) == 0)
							return 1;
						env[CURR_CHAR] = -1;
						step = LOOP;
					}
				case SHIFT:
					env[CURR_CHAR] = -1;
					if (errflag > 0)
						errflag--;
					step = SHIFT_RECOVER;
				case SHIFT_RECOVER:
					state = short(t[TABLE], n2);
					sp++;
					if (sp < (env[STACKSIZE] : Int)) {
						step = PUSH;
						continue;
					}
					save();
					return 2; // grow the stacks
				case PUSH:
					sstack()[sp + 1] = state;
					(env[V_STACK] : Array<Dynamic>)[sp + 1] = env[LVAL];
					(env[SYMB_START_STACK] : Array<Dynamic>)[sp + 1] = env[SYMB_START];
					(env[SYMB_END_STACK] : Array<Dynamic>)[sp + 1] = env[SYMB_END];
					step = LOOP;
				case REDUCE:
					var m = short(t[LEN], n);
					env[ASP] = sp;
					env[RULE_NUMBER] = n;
					env[RULE_LEN] = m;
					sp = sp - m + 1;
					m = short(t[LHS], n);
					var state1:Int = sstack()[sp];
					n1 = short(t[GINDEX], m);
					n2 = n1 + state1;
					if (n1 != 0 && n2 >= 0 && n2 <= tsize() && short(t[CHECK], n2) == state1)
						state = short(t[TABLE], n2);
					else
						state = short(t[DGOTO], m);
					if (sp < (env[STACKSIZE] : Int)) {
						step = SEMANTIC_ACTION;
						continue;
					}
					save();
					return 3; // grow the stacks
				case SEMANTIC_ACTION:
					save();
					return 4; // compute the semantic action
			}
		}
	}
}
