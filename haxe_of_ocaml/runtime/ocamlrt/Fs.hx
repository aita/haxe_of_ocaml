package ocamlrt;

/**
	The file system, for each target: Node's fs on JS, sys elsewhere. File contents are strings of
	one character per byte. Failures raise Sys_error with the message the C library gives.
**/
class Fs {
	static function fail(path:String, msg:String):Dynamic
		return Prims.sysError(path + ": " + msg);

	#if !js
	/** f, a failure of which raises Sys_error **/
	static function guard<T>(path:String, f:Void->T):T {
		try {
			return f();
		} catch (e:Dynamic) {
			var m = Std.string(e);
			for (known in ["No such file or directory", "File exists", "Is a directory", "Not a directory", "Permission denied",
				"Directory not empty"])
				if (m.indexOf(known) >= 0)
					return fail(path, known);
			return fail(path, m);
		}
	}
	#end

	#if js
	static function fs():Dynamic
		return js.Syntax.code("require('fs')");

	static function call(path:String, f:Void->Dynamic):Dynamic {
		try {
			return f();
		} catch (e:Dynamic) {
			var code:String = untyped e.code;
			return fail(path, switch code {
				case "ENOENT": "No such file or directory";
				case "EEXIST": "File exists";
				case "EISDIR": "Is a directory";
				case "ENOTDIR": "Not a directory";
				case "EACCES" | "EPERM": "Permission denied";
				case "ENOTEMPTY": "Directory not empty";
				case _: Std.string(untyped e.message);
			});
		}
	}
	#end

	public static function exists(path:String):Bool {
		#if js
		return fs().existsSync(path);
		#elseif sys
		return sys.FileSystem.exists(path);
		#else
		return false;
		#end
	}

	public static function isDirectory(path:String):Bool {
		if (!exists(path))
			fail(path, "No such file or directory");
		#if js
		return call(path, () -> fs().statSync(path).isDirectory());
		#elseif sys
		return sys.FileSystem.isDirectory(path);
		#else
		return false;
		#end
	}

	public static function read(path:String):String {
		if (!exists(path))
			fail(path, "No such file or directory");
		if (isDirectory(path))
			fail(path, "Is a directory");
		#if js
		return call(path, () -> fs().readFileSync(path, "latin1"));
		#elseif sys
		var b = guard(path, () -> sys.io.File.getBytes(path));
		var buf = new StringBuf();
		for (i in 0...b.length)
			buf.addChar(b.get(i));
		return buf.toString();
		#else
		return "";
		#end
	}

	public static function write(path:String, s:String):Void {
		#if js
		call(path, () -> fs().writeFileSync(path, s, "latin1"));
		#elseif sys
		var b = haxe.io.Bytes.alloc(s.length);
		for (i in 0...s.length)
			b.set(i, StringTools.fastCodeAt(s, i));
		try
			sys.io.File.saveBytes(path, b)
		catch (_:Dynamic)
			fail(path, exists(path) ? "Permission denied" : "No such file or directory");
		#end
	}

	public static function remove(path:String):Void {
		if (!exists(path))
			fail(path, "No such file or directory");
		if (isDirectory(path))
			fail(path, "Is a directory");
		#if js
		call(path, () -> fs().unlinkSync(path));
		#elseif sys
		guard(path, () -> sys.FileSystem.deleteFile(path));
		#end
	}

	public static function rename(from:String, to:String):Void {
		if (!exists(from))
			fail(from, "No such file or directory");
		#if js
		call(from, () -> fs().renameSync(from, to));
		#elseif sys
		guard(from, () -> sys.FileSystem.rename(from, to));
		#end
	}

	public static function mkdir(path:String, perm:Int):Void {
		if (exists(path))
			fail(path, "File exists");
		#if js
		call(path, () -> fs().mkdirSync(path, {mode: perm}));
		#elseif sys
		var parent = haxe.io.Path.directory(path);
		if (parent != "" && !exists(parent))
			fail(path, "No such file or directory");
		guard(path, () -> sys.FileSystem.createDirectory(path));
		#end
	}

	public static function rmdir(path:String):Void {
		if (!exists(path))
			fail(path, "No such file or directory");
		if (!isDirectory(path))
			fail(path, "Not a directory");
		if (readDir(path).length > 0)
			fail(path, "Directory not empty");
		#if js
		call(path, () -> fs().rmdirSync(path));
		#elseif sys
		guard(path, () -> sys.FileSystem.deleteDirectory(path));
		#end
	}

	public static function readDir(path:String):Array<String> {
		if (!isDirectory(path))
			fail(path, "Not a directory");
		#if js
		return call(path, () -> fs().readdirSync(path));
		#elseif sys
		return guard(path, () -> sys.FileSystem.readDirectory(path));
		#else
		return [];
		#end
	}

	public static function getCwd():String {
		#if js
		return js.Syntax.code("process.cwd()");
		#elseif sys
		var d = Sys.getCwd();
		return d.length > 1 && (StringTools.endsWith(d, "/") || StringTools.endsWith(d, "\\")) ? d.substr(0, d.length - 1) : d;
		#else
		return "/";
		#end
	}

	public static function setCwd(path:String):Void {
		if (!exists(path))
			fail(path, "No such file or directory");
		#if js
		call(path, () -> js.Syntax.code("process.chdir({0})", path));
		#elseif sys
		guard(path, () -> Sys.setCwd(path));
		#end
	}

	public static function command(cmd:String):Int {
		#if js
		var r:Dynamic = js.Syntax.code("require('child_process').spawnSync('/bin/sh', ['-c', {0}], {stdio: 'inherit'})", cmd);
		return r.status == null ? 255 : r.status;
		#elseif python
		return python.Syntax.code("__import__('subprocess').call({0}, shell=True)", cmd);
		#elseif sys
		return Sys.command("/bin/sh", ["-c", cmd]);
		#else
		return 127;
		#end
	}

	public static function getEnv(name:String):Null<String> {
		#if js
		var v:Dynamic = js.Syntax.code("process.env[{0}]", name);
		return v == null ? null : v;
		#elseif sys
		return Sys.getEnv(name);
		#else
		return null;
		#end
	}

	public static function args():Array<String> {
		#if js
		var a:Array<String> = js.Syntax.code("process.argv.slice(1)");
		return a;
		#elseif sys
		var program = try Sys.programPath() catch (_:Dynamic) "";
		return [program == null ? "" : program].concat(Sys.args());
		#else
		return [""];
		#end
	}
}
