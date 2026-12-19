package ocamlrt;

import haxe.Int64;

/** BLAKE2b (RFC 7693), for Digest.BLAKE2*: a state that takes bytes, and gives a hash of 1..64 bytes. **/
class Blake2b {
	static var IV:Array<Int64> = [
		Int64.make(0x6a09e667, 0xf3bcc908), Int64.make(0xbb67ae85, 0x84caa73b), Int64.make(0x3c6ef372, 0xfe94f82b),
		Int64.make(0xa54ff53a, 0x5f1d36f1), Int64.make(0x510e527f, 0xade682d1), Int64.make(0x9b05688c, 0x2b3e6c1f),
		Int64.make(0x1f83d9ab, 0xfb41bd6b), Int64.make(0x5be0cd19, 0x137e2179)
	];

	static var SIGMA:Array<Array<Int>> = [
		[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
		[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4], [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
		[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13], [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
		[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11], [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
		[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5], [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
	];

	var h:Array<Int64>;
	var t:Int64;
	var buf:Array<Int>;
	var outlen:Int;

	public function new(outlen:Int, key:String) {
		this.outlen = outlen;
		h = IV.copy();
		h[0] = h[0] ^ Int64.make(0, 0x01010000 ^ (key.length << 8) ^ outlen);
		t = Int64.make(0, 0);
		buf = [];
		if (key.length > 0) {
			for (i in 0...key.length)
				buf.push(StringTools.fastCodeAt(key, i) & 0xFF);
			while (buf.length < 128)
				buf.push(0);
		}
	}

	static inline function rotr(x:Int64, n:Int):Int64
		return Int64.ushr(x, n) | (x << (64 - n));

	function compress(block:Array<Int>, last:Bool):Void {
		var m:Array<Int64> = [];
		for (i in 0...16) {
			var lo = 0, hi = 0;
			for (j in 0...4) {
				lo |= firrt.Fir.lsl32(block[i * 8 + j], 8 * j);
				hi |= firrt.Fir.lsl32(block[i * 8 + 4 + j], 8 * j);
			}
			m.push(Int64.make(hi, lo));
		}
		var v = h.concat(IV);
		v[12] = v[12] ^ t;
		if (last)
			v[14] = v[14] ^ Int64.make(-1, -1);
		inline function g(a:Int, b:Int, c:Int, d:Int, x:Int64, y:Int64) {
			v[a] = v[a] + v[b] + x;
			v[d] = rotr(v[d] ^ v[a], 32);
			v[c] = v[c] + v[d];
			v[b] = rotr(v[b] ^ v[c], 24);
			v[a] = v[a] + v[b] + y;
			v[d] = rotr(v[d] ^ v[a], 16);
			v[c] = v[c] + v[d];
			v[b] = rotr(v[b] ^ v[c], 63);
		}
		for (r in 0...12) {
			var s = SIGMA[r % 10];
			g(0, 4, 8, 12, m[s[0]], m[s[1]]);
			g(1, 5, 9, 13, m[s[2]], m[s[3]]);
			g(2, 6, 10, 14, m[s[4]], m[s[5]]);
			g(3, 7, 11, 15, m[s[6]], m[s[7]]);
			g(0, 5, 10, 15, m[s[8]], m[s[9]]);
			g(1, 6, 11, 12, m[s[10]], m[s[11]]);
			g(2, 7, 8, 13, m[s[12]], m[s[13]]);
			g(3, 4, 9, 14, m[s[14]], m[s[15]]);
		}
		for (i in 0...8)
			h[i] = h[i] ^ v[i] ^ v[i + 8];
	}

	/** takes a byte; a full block is compressed once more bytes come, as the last block is special **/
	public function add(b:Int):Void {
		if (buf.length == 128) {
			t = t + Int64.ofInt(128);
			compress(buf, false);
			buf = [];
		}
		buf.push(b & 0xFF);
	}

	public function digest():String {
		t = t + Int64.ofInt(buf.length);
		while (buf.length < 128)
			buf.push(0);
		compress(buf, true);
		var s = new StringBuf();
		for (i in 0...outlen) {
			var w = h[i >> 3];
			var k = i & 7;
			var word = k < 4 ? w.low : w.high;
			s.addChar((word >>> (8 * (k & 3))) & 0xFF);
		}
		return s.toString();
	}
}
