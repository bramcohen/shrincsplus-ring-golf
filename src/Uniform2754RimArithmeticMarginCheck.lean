import Uniform2754RimArithmeticMargin
import Uniform2754RimArithmeticEndExact78Share2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 18000000
set_option maxRecDepth 29000

theorem marginChecked : marginTest candidate78 = true := by decide +kernel

theorem candidate78_margin (c h : ℕ) (hc : c+h ≤ 78) (hh : 3 ≤ h) :
    (get (lookup candidate78 c) h : ℚ) / paddedDen 78 h + 1 / 2^58 ≤ limit sparseReceipt c h :=
  marginReceipt marginChecked c h hc hh

#print axioms candidate78_margin
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
