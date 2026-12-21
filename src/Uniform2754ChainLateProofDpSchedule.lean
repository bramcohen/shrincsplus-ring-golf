import Uniform2754ChainLateProofDpRegisters
import Uniform2754ChainLateProofDpLaneStep
import Uniform2754ChainLateProofDpValid
import Uniform2754ChainLateProofDpAdmission

/-! The operator bound for a history read from a concrete schedule. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

def stateAt (coarse : Bool) (k : Fin 3) (x : Ticket) (y : Bucket n)
    (a : Schedule n j) (t : ℕ) :=
  let C := retained k x y a t
  let A := eligibility k x y a
  registers coarse k x y a t (flagsAt k x y (encode k x y a) t)
    (liveList A (t/4) t C) (deadList A (t/4) t C)

theorem schedule_step (plan : admissibleStops k x y a r) {t : ℕ} (hi : t ≤ j)
    (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (cont : Hist → ℚ)
    (hr : ∀ u d v, 0 ≤ rate u d v) (mono : ∀ u d, rate u d true ≤ rate u d false)
    (hp : ∀ l d u b, 0 ≤ price l d u b) (nn : ∀ s, 0 ≤ cont s) :
    let h := stateAt coarse k x y a t
    laneStep j t rate h (poolsAt k x y a t) (counted k x y a 0 t) coarse price cont
      (eligibility k x y a) (retained k x y a t) ≤ stepOp n j t coarse rate price cont h := by
  dsimp only
  exact lane_step_le _ _ _ _ _ _ _ _ _ _ _ (register_pools _ _ _ _ _ plan hi)
    hr mono hp nn rfl rfl rfl

theorem state_bucket (coarse : Bool) (t : ℕ) :
    (stateAt coarse k x y a (t+1)).bucket =
      resetBucket j t coarse (stateAt coarse k x y a t) := by
  by_cases early : t < startDate j
  · simp [stateAt,registers,resetBucket,early.le,early.ne,show t+1 ≤ startDate j by omega]
  · unfold stateAt
    dsimp only
    rw [register_bucket _ _ _ _ _ (le_of_not_gt early)]
    simp [registers,show ¬t+1 ≤ startDate j by omega]

theorem state_count (coarse : Bool) (t : ℕ) :
    (stateAt coarse k x y a (t+1)).count =
      (counted k x y a (lowerDate j t) (t+1)).card := by
  simp [stateAt,registers,lowerDate]

theorem state_live_bound (coarse : Bool) (t : ℕ) :
    let h := stateAt coarse k x y a t
    h.liveMasks.length ≤ h.live := by
  simp only [stateAt,registers,liveList,mask_length]
  exact card_le_card inter_subset_right

#print axioms schedule_step
#print axioms state_bucket
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
