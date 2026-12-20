import Uniform2754ChainWarmProofTraceShadowReadout
import Uniform2754ChainWarmProofTraceShadowLive

namespace WarmCore.Intake.Shadow
open Finset LinearRow

deriving instance DecidableEq for Cell

theorem output_as_eval (out : LinearRow Cell) (z : Cell) :
    outputWeight out z = out.eval (fun x => if z = x then 1 else 0) := by
  simp only [eval, outputWeight, ite_mul, one_mul, zero_mul]

/-- Sum over a coordinate present at most once. The selected index may
lie outside the guard, in which case the sum is zero. -/
private theorem pick_le (n j : ℕ) (f : ℕ → ℚ) {v : ℚ} (hv : 0 ≤ v)
    (hz : ∀ i, j ≠ i → f i = 0) (h : f j ≤ v) : ∑ i ∈ range n, f i ≤ v := by
  by_cases hj : j ∈ range n
  · rw [sum_eq_single_of_mem j hj (fun i _ hi => hz i (Ne.symm hi))]
    exact h
  · rw [sum_eq_zero (fun i hi => hz i (by rintro rfl; contradiction))]
    exact hv

theorem live_weight (q k : ℕ) (z : Cell) :
    outputWeight (liveRow q k) z ≤ if z.k = k then (1:ℚ) else 0 := by
  rcases z with ⟨r,i,g,c,F,G,C⟩
  rw [output_as_eval]
  simp only [liveRow, eval_batch, eval_atom, Cell.mk.injEq]
  by_cases hr : r = k
  · subst r
    simp only [if_true, true_and]
    apply pick_le _ i _ zero_le_one
    · intro j hj; simp [hj]
    apply pick_le _ g _ zero_le_one
    · intro j hj; simp [hj]
    apply pick_le _ c _ zero_le_one
    · intro j hj; simp [hj]
    apply pick_le _ F _ zero_le_one
    · intro j hj; simp [hj]
    apply pick_le _ G _ zero_le_one
    · intro j hj; simp [hj]
    apply pick_le _ C _ zero_le_one
    · intro j hj; simp [hj]
    split_ifs <;> simp
  · simp [hr]

#print axioms live_weight
/-- The final bound needs just two projections of a class. It works with
finer partitions, including different ones at earlier stages. -/
theorem class_live {κ : Type} [DecidableEq κ]
    {N q : ℕ} {p : ℚ} {I : Finset (Cell × ℕ)} {C : Finset κ}
    {cls : Cell × ℕ → κ} {A : κ → ℚ} {K : Cell → ℕ → ℚ}
    (supp : Supports Cell.size N K I) (hq : q ≤ N) (hp : 0 ≤ p)
    (cap : ∀ x ∈ I, x.2 ≤ N) (cover : ∀ x ∈ I, cls x ∈ C)
    (nonneg : ∀ z d, 0 ≤ K z d)
    (bound : ∀ c ∈ C, classSum I cls (atDegree Cell.size K) c ≤ A c)
    (degree live : κ → ℕ) (k : ℕ)
    (hdeg : ∀ x ∈ I, degree (cls x) = x.2)
    (hlive : ∀ x ∈ I, live (cls x) = x.1.k) :
    (liveRow q k).eval (fun z => evalK N p q z.size (K z)) ≤
      p^q * ∑ c ∈ C.filter (fun c => live c = k), A c * (q.descFactorial (degree c) : ℚ) := by
  have h := class_output supp hq hp cap cover nonneg bound (liveRow q k) degree
    (fun c => if live c = k then 1 else 0) hdeg
    (fun x hx => by rw [hlive x hx]; exact live_weight q k x.1)
    (fun _ _ => by split <;> simp)
  refine h.trans (le_of_eq ?_)
  rw [sum_filter, Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  split <;> simp [mul_left_comm]

#print axioms class_live
end WarmCore.Intake.Shadow
