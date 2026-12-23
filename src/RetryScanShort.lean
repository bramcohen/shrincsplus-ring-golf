import RetryState
import ShortChanceOldLoss
import RootCountScan
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
attribute [local irreducible] Offer.pick Offer.failed Scan.gate acceptSplit hit loss rate
variable {F : Frozen} {a : Bad}

/-! UNTESTED. The ordinary per-request failure bound at the shorter fuel 2^25, from the same lower envelope and the
old rate bound: `loss (2^25) 26 <= 1/2^389` (`loss_25`). The fuel 2^26 theorem is unchanged. -/

/-- UNTESTED. Ordinary failure at fuel 2^25. -/
theorem ordinaryFailure25 (o : Ordinary F a) :
    1-CountCert.play F unitPay (2^25) ≤ 1/2^389 := by
  apply le_trans _ loss_25
  exact sub_le_comm.mp (lower o _ {} (clean_empty a) 26 (by decide))
#print axioms ordinaryFailure25
end
end Short2755.Primary.RootGame.RetryBudget
