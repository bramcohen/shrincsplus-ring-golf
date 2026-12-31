import Uniform2754OrdinaryHistoryArrivalState
import Uniform2754OrdinaryHistoryBucketWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ} {g : H → Status}
 {F : (H → Run) → ℚ} {B z : ℚ}
def plainKeep (u b k : ℕ) (g : H → Status) (F : (H → Run) → ℚ) :=
 ∑ r ∈ available u b g,(∏ j,fee u b (g j) (r j))*
   (if count g (Choice.plain ∘ r) < k then F r else 0)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
