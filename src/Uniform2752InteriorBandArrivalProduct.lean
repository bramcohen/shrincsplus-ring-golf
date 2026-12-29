import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! One dated arrival, Interior §6. Before summing over dates
we may charge any chosen arrival at its own price with only
the entering centers deducted, then use the maximum for the rest. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def net (p c : ℚ) (i : ℕ) := max (p-c-i) 0

theorem net_le {p P : ℚ} (h : p ≤ P) (c : ℚ) (i : ℕ) :
    net p c i ≤ net P c i :=
  max_le_max (sub_le_sub_right (sub_le_sub_right h _) _) le_rfl

theorem exchange {p P : ℚ} (h : p ≤ P) (c : ℚ) (r : ℕ) :
    net P c 0 * net p c r ≤ net p c 0 * net P c r := by
  by_cases pos : 0 < p-c-r
  · simp only [net,Nat.cast_zero,sub_zero,max_eq_left (show 0 ≤ p-c-r by linarith),
      max_eq_left (show 0 ≤ P-c-r by linarith),max_eq_left (show 0 ≤ p-c by linarith),
      max_eq_left (show 0 ≤ P-c by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α := ℚ) r)]
  rw [show net p c r = 0 from max_eq_right (le_of_not_gt pos),mul_zero]
  exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

variable {n : ℕ} (p : Fin (n+1) → ℚ) (P c : ℚ)

def tail := ∏ i ∈ (univ : Finset (Fin (n+1))).erase 0, net P c i.val

theorem dated (cap : ∀ i, p i ≤ P) (r : Fin (n+1)) :
    (∏ i, net (p i) c i.val) ≤ net (p r) c 0 * tail (n := n) P c := by
  rw [← mul_prod_erase _ (fun i => net (p i) c i.val) (mem_univ 0)]
  unfold tail
  by_cases hz : r = 0
  · subst r
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod (fun _ _ => le_max_right _ _) (fun i _ => net_le (cap i) c i.val))
      (le_max_right _ _)
  have hr : r ∈ (univ : Finset (Fin (n+1))).erase 0 := mem_erase.mpr ⟨hz,mem_univ r⟩
  rw [← mul_prod_erase _ (fun i => net (p i) c i.val) hr,
    ← mul_prod_erase _ (fun i => net P c i.val) hr,← mul_assoc,← mul_assoc]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => le_max_right _ _)
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  · exact (mul_le_mul_of_nonneg_right (net_le (cap 0) c 0) (le_max_right _ _)).trans
      (exchange (cap r) c r.val)
  exact prod_le_prod (fun _ _ => le_max_right _ _) (fun i _ => net_le (cap i) c i.val)

#print axioms dated
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
