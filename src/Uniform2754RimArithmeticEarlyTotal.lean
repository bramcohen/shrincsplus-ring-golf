import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEarlyCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

private theorem step0 : earlyInterval 0 32 = (eval% earlyInterval 0 32) := by decide +kernel
private theorem step32 : earlyInterval 32 32 = (eval% earlyInterval 32 32) := by decide +kernel
private theorem step64 : earlyInterval 64 32 = (eval% earlyInterval 64 32) := by decide +kernel
private theorem step96 : earlyInterval 96 32 = (eval% earlyInterval 96 32) := by decide +kernel
private theorem step128 : earlyInterval 128 32 = (eval% earlyInterval 128 32) := by decide +kernel
private theorem step160 : earlyInterval 160 32 = (eval% earlyInterval 160 32) := by decide +kernel
private theorem step192 : earlyInterval 192 32 = (eval% earlyInterval 192 32) := by decide +kernel
private theorem step224 : earlyInterval 224 32 = (eval% earlyInterval 224 32) := by decide +kernel
private theorem step256 : earlyInterval 256 32 = (eval% earlyInterval 256 32) := by decide +kernel
private theorem step288 : earlyInterval 288 32 = (eval% earlyInterval 288 32) := by decide +kernel
private theorem step320 : earlyInterval 320 32 = (eval% earlyInterval 320 32) := by decide +kernel
private theorem step352 : earlyInterval 352 32 = (eval% earlyInterval 352 32) := by decide +kernel
private theorem step384 : earlyInterval 384 32 = (eval% earlyInterval 384 32) := by decide +kernel
private theorem step416 : earlyInterval 416 32 = (eval% earlyInterval 416 32) := by decide +kernel
private theorem step448 : earlyInterval 448 8 = (eval% earlyInterval 448 8) := by decide +kernel

theorem early_checked : earlyInterval 0 456 = (get (lookup candidate78 0) 3 : ℤ) := by
  have h := early_join 0 448 8 (early_join 0 416 32 (early_join 0 384 32 (early_join 0 352 32 (early_join 0 320 32 (early_join 0 288 32 (early_join 0 256 32 (early_join 0 224 32 (early_join 0 192 32 (early_join 0 160 32 (early_join 0 128 32 (early_join 0 96 32 (early_join 0 64 32 (early_join 0 32 32 (step0) step32) step64) step96) step128) step160) step192) step224) step256) step288) step320) step352) step384) step416) step448
  exact h.trans (by decide +kernel)

#print axioms early_checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
