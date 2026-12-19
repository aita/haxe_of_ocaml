package unit.teststd.haxe.io;

class TestFPHelper extends unit.Test {
	public function test() {
		function fp32( f : Float ) : Float {
			return haxe.io.FPHelper.i32ToFloat(haxe.io.FPHelper.floatToI32(f));
		}

		feq(fp32( -1.3 ), -1.2999999523162842);
		feq(fp32( 15.999999 ), 15.999999046325684);
		eq(fp32( 15.999999999 ), 16);
		eq(fp32( 16 ), 16);
		eq(fp32( 16.000000001 ), 16);
		feq(fp32( 16.000001 ), 16.000001907348633);
	}

	public function testDoubleToI64() {
		// the halves are signed Int32s
		var bits = haxe.io.FPHelper.doubleToI64(0.1);
		eq(bits.high, 0x3FB99999);
		eq(bits.low, -1717986918);
		feq(haxe.io.FPHelper.i64ToDouble(bits.low, bits.high), 0.1);
		eq(haxe.io.FPHelper.doubleToI64(-1.0).high, -1074790400); // 0xBFF00000
		t(haxe.io.FPHelper.doubleToI64(-1.0).high < 0);
	}
}
