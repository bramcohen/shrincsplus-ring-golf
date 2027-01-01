import Uniform2754RimArithmeticEarlyCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

private def v0 : ℤ := eval% earlyInterval 0 32
private def v32 : ℤ := eval% earlyInterval 32 32
private def v64 : ℤ := eval% earlyInterval 64 32
private def v96 : ℤ := eval% earlyInterval 96 32
private def v128 : ℤ := eval% earlyInterval 128 32
private def v160 : ℤ := eval% earlyInterval 160 32
private def v192 : ℤ := eval% earlyInterval 192 32
private def v224 : ℤ := eval% earlyInterval 224 32
private def v256 : ℤ := eval% earlyInterval 256 32
private def v288 : ℤ := eval% earlyInterval 288 32
private def v320 : ℤ := eval% earlyInterval 320 32
private def v352 : ℤ := eval% earlyInterval 352 32
private def v384 : ℤ := eval% earlyInterval 384 32
private def v416 : ℤ := eval% earlyInterval 416 32
private def v448 : ℤ := eval% earlyInterval 448 8

private def f64 : ℤ := eval% (v0 + v32)
private def f96 : ℤ := eval% (f64 + v64)
private def f128 : ℤ := eval% (f96 + v96)
private def f160 : ℤ := eval% (f128 + v128)
private def f192 : ℤ := eval% (f160 + v160)
private def f224 : ℤ := eval% (f192 + v192)
private def f256 : ℤ := eval% (f224 + v224)
private def f288 : ℤ := eval% (f256 + v256)
private def f320 : ℤ := eval% (f288 + v288)
private def f352 : ℤ := eval% (f320 + v320)
private def f384 : ℤ := eval% (f352 + v352)
private def f416 : ℤ := eval% (f384 + v384)
private def f448 : ℤ := eval% (f416 + v416)
private def f456 : ℤ := eval% (f448 + v448)

private theorem step0 : earlyInterval 0 32 = v0 := by decide +kernel
private theorem step32 : earlyInterval 32 32 = v32 := by decide +kernel
private theorem first64 : earlyInterval 0 64 = f64 := (early_join 0 32 32 step0 step32).trans (by decide +kernel)
private theorem step64 : earlyInterval 64 32 = v64 := by decide +kernel
private theorem first96 : earlyInterval 0 96 = f96 := (early_join 0 64 32 first64 step64).trans (by decide +kernel)
private theorem step96 : earlyInterval 96 32 = v96 := by decide +kernel
private theorem first128 : earlyInterval 0 128 = f128 := (early_join 0 96 32 first96 step96).trans (by decide +kernel)
private theorem step128 : earlyInterval 128 32 = v128 := by decide +kernel
private theorem first160 : earlyInterval 0 160 = f160 := (early_join 0 128 32 first128 step128).trans (by decide +kernel)
private theorem step160 : earlyInterval 160 32 = v160 := by decide +kernel
private theorem first192 : earlyInterval 0 192 = f192 := (early_join 0 160 32 first160 step160).trans (by decide +kernel)
private theorem step192 : earlyInterval 192 32 = v192 := by decide +kernel
private theorem first224 : earlyInterval 0 224 = f224 := (early_join 0 192 32 first192 step192).trans (by decide +kernel)
private theorem step224 : earlyInterval 224 32 = v224 := by decide +kernel
private theorem first256 : earlyInterval 0 256 = f256 := (early_join 0 224 32 first224 step224).trans (by decide +kernel)
private theorem step256 : earlyInterval 256 32 = v256 := by decide +kernel
private theorem first288 : earlyInterval 0 288 = f288 := (early_join 0 256 32 first256 step256).trans (by decide +kernel)
private theorem step288 : earlyInterval 288 32 = v288 := by decide +kernel
private theorem first320 : earlyInterval 0 320 = f320 := (early_join 0 288 32 first288 step288).trans (by decide +kernel)
private theorem step320 : earlyInterval 320 32 = v320 := by decide +kernel
private theorem first352 : earlyInterval 0 352 = f352 := (early_join 0 320 32 first320 step320).trans (by decide +kernel)
private theorem step352 : earlyInterval 352 32 = v352 := by decide +kernel
private theorem first384 : earlyInterval 0 384 = f384 := (early_join 0 352 32 first352 step352).trans (by decide +kernel)
private theorem step384 : earlyInterval 384 32 = v384 := by decide +kernel
private theorem first416 : earlyInterval 0 416 = f416 := (early_join 0 384 32 first384 step384).trans (by decide +kernel)
private theorem step416 : earlyInterval 416 32 = v416 := by decide +kernel
private theorem first448 : earlyInterval 0 448 = f448 := (early_join 0 416 32 first416 step416).trans (by decide +kernel)
private theorem step448 : earlyInterval 448 8 = v448 := by decide +kernel
private theorem first456 : earlyInterval 0 456 = f456 := (early_join 0 448 8 first448 step448).trans (by decide +kernel)

theorem early_checked : earlyInterval 0 456 = (get (lookup candidate78 0) 3 : ℤ) :=
  first456.trans (by decide +kernel)

#print axioms early_checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
