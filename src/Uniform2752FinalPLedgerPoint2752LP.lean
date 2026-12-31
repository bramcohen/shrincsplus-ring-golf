import Uniform2752FinalPLedgerP
import Uniform2752FinalPLedgerPoint2752
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
open scoped Classical
noncomputable section
theorem ledger_point2752LP {a dd : ℚ} (total : a+dd ≤ 22400) (hd : dd ≤ 3200)
  (mean : Draw2754P.ratio point2752 * actualGrid.sumFee Load.linearFee ≤ 40000/10^6)
  (high : Draw2754P.ratio point2752 * (actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6) :
  External.LedgerP actualLaw largeLaw a dd := by
 have nl : 0 ≤ actualGrid.sumFee Load.linearFee := sumFee_nonneg _ _ Load.linearNN
 have nh : 0 ≤ actualHeavy.pooledCost + 2/10^16 := by
  have := pooledCost_nonneg actualHeavy
  linarith
 have r1 := ratio_point2752_one_le
 have hl := le_mul_of_one_le_left nl r1
 have hh := le_mul_of_one_le_left nh r1
 exact
 { pool := total
   hd := hd
   mean := hl.trans mean
   hc := hh.trans high
   nx := lowPos
   ny := abovePos
   localPrice := fun k n b => (rangeCover k n b).le }
#print axioms ledger_point2752LP
end
end Short2755.Primary.RootGame.Alias29.Reentry
