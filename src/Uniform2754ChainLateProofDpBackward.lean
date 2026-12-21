import Uniform2754ChainLateProofDpMonotone

/-! Evaluate the remaining dates by the two supplied operators. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable (n j : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (pi ph pz : ℕ)

private theorem map_nn {α : Type} (L : List α) (f : α → ℚ)
    (nn : ∀ a, 0 ≤ f a) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (nn a) ih

theorem final_nn (hp : ∀ l r t b, 0 ≤ price l r t b) (h : Hist) :
    0 ≤ finalOp j price pi ph pz h := by
  simp only [finalOp,emitTo,or_true,if_true,decide_true]
  apply sum_nonneg
  intro m _
  apply mul_nonneg
  · apply mul_nonneg (by positivity)
    split
    · exact pair_nn _ _
    · exact zero_le_one
  · apply map_nn
    intro q
    refine mul_nonneg (thin_nn _ _ _ _) (mul_nonneg (hp _ _ _ _) ?_)
    have unit (b : Bool) : 0 ≤ (if b then (1 : ℚ) else 0) := by cases b <;> norm_num
    exact unit _

def backward : ℕ → Hist → ℚ
  | 0 => finalOp j price pi ph pz
  | d+1 => stepOp n j (j-(d+1)) coarse rate price (backward d)

def valueAt (t : ℕ) := backward n j coarse rate price pi ph pz (j-t)

theorem value_next {t : ℕ} (ht : t < j) :
    valueAt n j coarse rate price pi ph pz t =
      stepOp n j t coarse rate price (valueAt n j coarse rate price pi ph pz (t+1)) := by
  unfold valueAt
  rw [show j-t = j-(t+1)+1 by omega,backward,show j-(j-(t+1)+1) = t by omega]

theorem value_last :
    valueAt n j coarse rate price pi ph pz j = finalOp j price pi ph pz := by
  rw [valueAt,Nat.sub_self,backward]

theorem value_nn (hr : ∀ t d v, 0 ≤ rate t d v) (hp : ∀ l r t b, 0 ≤ price l r t b)
    (t : ℕ) (h : Hist) : 0 ≤ valueAt n j coarse rate price pi ph pz t h := by
  unfold valueAt
  generalize j-t = u
  induction u generalizing h with
  | zero => exact final_nn _ _ _ _ _ hp h
  | succ u ih => exact step_nn _ _ _ _ _ hr hp ih

#print axioms value_nn
#print axioms value_next
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
