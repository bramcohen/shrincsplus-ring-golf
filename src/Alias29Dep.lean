import Alias29Factor
import Mathlib.Order.Lattice.Nat
namespace Alias29.Transform.Dep
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
variable {U H : Type} {A : H → Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H] [∀ j, Fintype (A j)]
variable (emit : (j : H) → A j → U → ℕ) (wt : (j : H) → A j → ℚ)
def maximum (s : (j : H) → A j) (i : U) := univ.sup fun j => emit j (s j) i
omit [DecidableEq H] [Fintype U] [DecidableEq U] [∀ j, Fintype (A j)] in
theorem max_le (s : (j : H) → A j) (b : U → ℕ) :
    maximum emit s ≤ b ↔ ∀ j, emit j (s j) ≤ b := by
  simp only [maximum, Pi.le_def, Finset.sup_le_iff,mem_univ, forall_const]
  exact forall_comm
def row (b : U → ℕ) (j : H) :=
  ∑ z, if emit j z ≤ b then wt j z else 0
omit [Fintype U] [DecidableEq U] in
theorem independent (b : U → ℕ) :
    (∑ s : (j : H) → A j, if maximum emit s ≤ b then ∏ j, wt j (s j) else 0) =
    ∏ j, row emit wt b j := by
  unfold row
  rw [Fintype.prod_sum (κ:=A) (fun j z => if emit j z ≤ b then wt j z else 0)]

  refine sum_congr rfl fun s _ => ?_
  by_cases h : maximum emit s ≤ b
  · rw [if_pos h]
    exact prod_congr rfl fun j _ => (if_pos ((max_le emit s b).mp h j)).symm
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := not_forall.mp (mt (max_le emit s b).mpr h)
    exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm

theorem factor (n : U → ℕ) (hn : ∀ j z, emit j z ≤ n) (f : (U → ℕ) → ℚ) :
    (∑ s : (j : H) → A j, f (maximum emit s) * ∏ j, wt j (s j)) =
      ∑ b ∈ box n, coeff n f b * ∏ j, row emit wt b j := by
  calc
    _ = ∑ s : (j : H) → A j, ∑ b ∈ box n, coeff n f b *
        (if maximum emit s ≤ b then ∏ j, wt j (s j) else 0) := by
      refine sum_congr rfl fun s _ => ?_
      have eq := invert n (maximum emit s) ((max_le emit s n).mpr (fun j => hn j (s j))) f
      rw [← eq,sum_mul]
      exact sum_congr rfl fun b _ => by split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_sum,independent]
#print axioms factor
end
end Alias29.Transform.Dep
