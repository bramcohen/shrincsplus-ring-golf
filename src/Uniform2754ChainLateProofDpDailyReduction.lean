import Uniform2754ChainLateProofDpComparison
import Uniform2754ChainLateProofDpCloseCrowd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool) (price : List ℕ → List ℕ → ℕ → Bool → ℚ)

theorem daily_of_early (long : 12 ≤ j) (hj : j < 44) (hp : ∀ l d t b, 0 ≤ price l d t b)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ t > j, A t = ∅) → Prices j A price)
    (step : ∀ t < j, ∀ b : Node n j, Contracts k p (compatible k p coarse)
      (remaining k p coarse price n j) t b) :
    DailyCover k p coarse price n j := by
  intro t ht b
  rcases ht.eq_or_lt with rfl|early
  · exact close_crowd k p long hj coarse price prices _
      (value_nn _ _ _ _ _ _ _ _ (point_nn _) hp _) (value_last _ _ _ _ _ _ _ _) b
  · exact step t early b

#print axioms daily_of_early
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
