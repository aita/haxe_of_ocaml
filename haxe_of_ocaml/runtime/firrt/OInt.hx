package firrt;

/**
	An OCaml int: Haxe's Int where that has 64 bits (Python, PHP and Lua) or the int is 32 bits
	(JS, Neko, eval, Flash), a native 64-bit integer where Haxe's Int has 32 bits but the target has
	one (HashLink, the JVM and C++).
**/
typedef OInt = #if (hl || jvm || cpp) haxe.Int64 #else Int #end;
