import Uniform2754ChainLateProofDpConcrete
import Uniform2754ChainLateProofDpSubsets

/-! An explicit labeled action operator bounded by the computable step. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
noncomputable section
variable {n : ℕ} (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ)
    (h : Hist) (P : ℕ → Finset (Fin n)) (E : Finset (Fin n))

def laneActions (i : ℕ) (f : Output → ℚ) :=
  ∑ m ∈ range (if h.pending then 3 else 1),
    (if h.pending then pairWeight (rebated j (base j) t h.flags) m else 1) *
      laneChoices j t rate h i m f P E

theorem lane_actions_le {coarse : Bool} (p : Pools j t h P E coarse)
    (hr : ∀ u d v, 0 ≤ rate u d v) (mono : ∀ u d, rate u d true ≤ rate u d false)
    (i : ℕ) (f : Output → ℚ) (nn : ∀ o, 0 ≤ f o) :
    laneActions j t rate h P E i f ≤ actions n j t coarse rate h i 1 f := by
  rw [action_choices]
  apply sum_le_sum
  intro m _
  rw [one_mul]
  refine mul_le_mul_of_nonneg_left (lane_choices_le _ _ _ _ _ _ _ _ _ p hr mono nn) ?_
  split
  · exact pair_nn _ _
  · exact zero_le_one

variable (coarse : Bool) (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (cont : Hist → ℚ)
    (A : ℕ → Finset (Fin n)) (C : Finset (Fin n))

def laneStep :=
  (∑ S ∈ C.powerset, laneActions j t rate h P E S.card
    (evaluateSet j t coarse price cont h A C S)) / (2:ℚ)^C.card

theorem lane_step_le (p : Pools j t h P E coarse)
    (hr : ∀ u d v, 0 ≤ rate u d v) (mono : ∀ u d, rate u d true ≤ rate u d false)
    (hp : ∀ l r u b, 0 ≤ price l r u b) (nn : ∀ s, 0 ≤ cont s)
    (live : h.live = C.card) (l : h.liveMasks = liveList A (t/4) t C)
    (d : h.deadMasks = deadList A (t/4) t C) :
    laneStep j t rate h P E coarse price cont A C ≤ stepOp n j t coarse rate price cont h := by
  rw [labeled_stepOp j t coarse rate price cont h A C live l d]
  unfold laneStep
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S _
  apply lane_actions_le _ _ _ _ _ _ p hr mono
  intro o
  unfold evaluateSet
  dsimp only
  split
  · exact mul_nonneg (hp _ _ _ _) (nn _)
  · exact nn _

#print axioms lane_step_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
