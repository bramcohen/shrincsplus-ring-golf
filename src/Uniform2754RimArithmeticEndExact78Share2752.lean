import Uniform2754RimArithmeticEndExact78Closed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
abbrev candidate78 := ClosedTables.candidate78
theorem candidate78Checked : crossTest 78 candidate78 = true := ClosedTables.candidate78Checked
theorem candidate78_le (c h : ℕ) (hc : c+h ≤ 78) :
    (get (lookup candidate78 c) h : ℚ) / paddedDen 78 h ≤ limit sparseReceipt c h :=
  ClosedTables.candidate78_le c h hc
#print axioms candidate78Checked
#print axioms candidate78_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
