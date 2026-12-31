import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset
set_option autoImplicit false

def grant {ι : Type} (s : Finset ι) (B : ℕ) (a : ι → ℕ) (g : ι) :=
  B * a g / (∑ h ∈ s, a h)

theorem grant_sum {ι : Type} (s : Finset ι) (B : ℕ) (a : ι → ℕ) :
    (∑ g ∈ s, grant s B a g) ≤ B := by
  by_cases z : (∑ h ∈ s, a h) = 0
  · simp [grant, z]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
  rw [sum_mul, mul_sum]
  exact sum_le_sum fun g _ => Nat.div_mul_le_self (B * a g) _

theorem grant_iff {ι : Type} (s : Finset ι) (B : ℕ) (x : ι → ℕ) :
    (∑ g ∈ s, x g) ≤ B ↔
      ∃ a : ι → ℕ, ∀ g ∈ s, x g ≤ grant s B a g := by
  constructor
  · intro h
    refine ⟨x, fun g hg => ?_⟩
    by_cases z : (∑ i ∈ s, x i) = 0
    · have e : x g ≤ ∑ i ∈ s, x i :=
        single_le_sum (f := x) (fun i _ => Nat.zero_le _) hg
      rw [z] at e
      exact e.trans (Nat.zero_le _)
    unfold grant
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).mpr
    exact (Nat.mul_le_mul_left (x g) h).trans_eq (Nat.mul_comm (x g) B)
  · rintro ⟨a,h⟩
    exact (sum_le_sum h).trans (grant_sum s B a)

#print axioms grant_sum
#print axioms grant_iff
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
