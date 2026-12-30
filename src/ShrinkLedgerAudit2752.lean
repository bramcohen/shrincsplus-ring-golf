import Uniform2754RimArithmeticEndExact78Closed2752
import Uniform2754RimArithmeticEndExact78
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 32000000
theorem sameLedger78 : ClosedTables.candidate78 = candidate78 := rfl
theorem originalBound78 (c h : ℕ) (hc : c+h ≤ 78) :
    (get (lookup candidate78 c) h : ℚ) / paddedDen 78 h ≤ limit sparseReceipt c h := by
  rw [← sameLedger78]
  exact ClosedTables.candidate78_le c h hc
#print axioms sameLedger78
#print axioms originalBound78
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
