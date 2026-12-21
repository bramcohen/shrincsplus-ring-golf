import Uniform2754ChainLateProofDpPositive

/-! Pointwise continuation bounds compose through the actual history step. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset

theorem thin_nn (k l i a : ℕ) : 0 ≤ thinWeight k l i a := by
  unfold thinWeight
  split <;> positivity

private theorem list_mono {α : Type} (L : List α) {f g : α → ℚ}
    (h : ∀ a, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a) ih

variable {price : List ℕ → List ℕ → ℕ → Bool → ℚ}
    {rate : ℕ → ℕ → Bool → ℚ} (n j t : ℕ) (coarse : Bool) (h : Hist)

theorem evaluate_mono (hp : ∀ l r t b, 0 ≤ price l r t b)
    {f g : Hist → ℚ} (le : ∀ s, f s ≤ g s) (q : List ℕ × List ℕ) (o : Output) :
    evaluate j t coarse price f h q o ≤ evaluate j t coarse price g h q o := by
  unfold evaluate
  dsimp only
  split
  · exact mul_le_mul_of_nonneg_left (le _) (hp _ _ _ _)
  · exact le _

theorem step_mono (hr : ∀ t d v, 0 ≤ rate t d v) (hp : ∀ l r t b, 0 ≤ price l r t b)
    {f g : Hist → ℚ} (le : ∀ s, f s ≤ g s) :
    stepOp n j t coarse rate price f h ≤ stepOp n j t coarse rate price g h := by
  rw [step_fold,step_fold]
  apply sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left (list_mono _ ?_) (by positivity)
  intro q
  exact mul_le_mul_of_nonneg_left (actions_mono _ _ _ _ _ _ hr zero_le_one
    (evaluate_mono _ _ _ _ hp le q)) (thin_nn _ _ _ _)

theorem step_zero (rate : ℕ → ℕ → Bool → ℚ) (price : List ℕ → List ℕ → ℕ → Bool → ℚ) :
    stepOp n j t coarse rate price (fun _ => 0) h = 0 := by
  rw [step_actions]
  simp [evaluate,actions]

theorem step_nn (hr : ∀ t d v, 0 ≤ rate t d v) (hp : ∀ l r t b, 0 ≤ price l r t b)
    {f : Hist → ℚ} (nf : ∀ s, 0 ≤ f s) :
    0 ≤ stepOp n j t coarse rate price f h := by
  rw [←step_zero n j t coarse h rate price]
  exact step_mono _ _ _ _ _ hr hp nf

#print axioms step_mono
#print axioms step_nn
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
