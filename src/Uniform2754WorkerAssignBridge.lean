import Uniform2754WorkerAssign
import Uniform2754WorkerAssignCount
/-!
# Bridge from the ordered-assignment count to `WorkerAssign.coeff` (CH22 / CH24 link)

`Uniform2754WorkerAssignCount` bounds the total weight of ordered assignments of `m` roles to
fresh names `F` and reused names `R` with return fees `fee`. This file restates those bounds
in the form used by the cut links: with `|F| ≤ N` and `∑ fee ≤ P` the weight of assignments with
exactly `l` reused names is at most `m! * coeff N P m l`, and the total over all assignments is
at most `m! * total N P m = (N + P)^m`. Mathlib only, no new axioms.
-/
namespace Uniform2754.WorkerAssignBridge
open Finset

variable {α : Type*} [DecidableEq α] {m : ℕ}

/-- Exactly `l` reused names: weight at most `m! * coeff N P m l`. -/
theorem sum_reused_le_coeff (F R : Finset α) (hdisj : Disjoint F R) (fee : α → ℚ)
    (hfee : ∀ a, 0 ≤ fee a) {N P : ℚ} (hN : (F.card : ℚ) ≤ N) (hP : ∑ a ∈ R, fee a ≤ P)
    {l : ℕ} (hl : l ≤ m) :
    ∑ f ∈ (WorkerAssignCount.assignments F R m).filter
        (fun f => (WorkerAssignCount.reused R f).card = l), WorkerAssignCount.weight R fee f ≤
      (m.factorial : ℚ) * WorkerAssign.coeff N P m l := by
  rw [WorkerAssign.factorial_mul_coeff N P hl]
  refine (WorkerAssignCount.sum_reused_le F R hdisj fee hfee l).trans ?_
  have h0 : (0 : ℚ) ≤ F.card := Nat.cast_nonneg _
  have hs : 0 ≤ ∑ a ∈ R, fee a := sum_nonneg fun a _ => hfee a
  have a := pow_le_pow_left₀ h0 hN (m - l)
  have b := pow_le_pow_left₀ hs hP l
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul a b (pow_nonneg hs l) (le_trans (pow_nonneg h0 _) a)) (Nat.cast_nonneg _)

/-- All assignments: weight at most `m! * total N P m = (N + P)^m`. -/
theorem sum_weight_le_total (F R : Finset α) (hdisj : Disjoint F R) (fee : α → ℚ)
    (hfee : ∀ a, 0 ≤ fee a) {N P : ℚ} (hN : (F.card : ℚ) ≤ N) (hP : ∑ a ∈ R, fee a ≤ P)
    (m : ℕ) :
    ∑ f ∈ WorkerAssignCount.assignments F R m, WorkerAssignCount.weight R fee f ≤
      (m.factorial : ℚ) * WorkerAssign.total N P m := by
  rw [WorkerAssignCount.sum_weight_le F R hdisj fee, mul_comm, WorkerAssign.total_mul_factorial]
  have h0 : (0 : ℚ) ≤ F.card + ∑ a ∈ R, fee a :=
    add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun a _ => hfee a)
  exact pow_le_pow_left₀ h0 (add_le_add hN hP) m

#print axioms sum_reused_le_coeff
#print axioms sum_weight_le_total
end Uniform2754.WorkerAssignBridge
