import Alias29ExternalRetry
import ShortChanceOldLoss
namespace Short2755.Primary.RootGame.Alias29.External.Search
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch RetryBudget
variable (u : Key)
variable {S : Type} (update : S → Answer → Option S)

/-! UNTESTED. The batch bound of `batch` at the shorter fuel 2^25: the same lower envelope with the old rate
bound already gives 1/2^389 per request there (`RetryBudget.loss_25`), hence 1/2^348 for at most 2^41
requests. The fuel 2^26 theorem is unchanged. -/

/-- UNTESTED. Batch bound at fuel 2^25. -/
theorem batch25 (s : S) (n : ℕ) (hn : n ≤ 2^41) :
    1 - (prob u update (2^25) s 26)^n ≤ 1/2^348 := by
  have z : 1-prob u update (2^25) s 26 ≤ 1/2^389 :=
    (sub_le_comm.mp (lower u update (2^25) s 26)).trans RetryBudget.loss_25
  exact sub_le_comm.mp (AllRows.many _ n (nonnegative _ _ _ _ _) z hn)
#print axioms batch25
end
end Short2755.Primary.RootGame.Alias29.External.Search
