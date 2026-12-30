import Uniform2752InteriorBandExitStep
import Uniform2752InteriorBandAllowances

/-! The single immediate exit following a non-arriving near witness
uses the separate exit unit, including at guard date 44. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset Sieve.Large.Direct.Frame
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem single_exit {j i x s z : ℕ} {triple guard : Bool}
    (hj : j ≤ 27) (age : i ≤ 5) (short : triple = true → i ≤ 1)
    (atGuard : guard = true → s = 44)
    (sep : reaches x (s-(j+i+2)) z → (if guard then 9 else 10) ≤ s-(j+i+2)) :
    surcharge s z (some (x,j+i+1)) ≤ exitUnit triple (s-j) := by
  have ten : reaches x (s-(j+i+1+1)) z → 10 ≤ s-(j+i+1+1) := by
    intro reach
    cases guard
    · exact sep reach
    · have := atGuard rfl
      omega
  rw [surcharge]
  by_cases big : 1 < exitCost x (j+i+1) s z
  · obtain ⟨whereAt,cap⟩ := cost_support (g := false) ten big
    simp only [exitsAt,Bool.false_eq_true,false_and,or_false] at whereAt
    have inRange : 12 ≤ s-j ∧ s-j < (if triple then 14 else 18) := by
      cases triple
      · simp only [Bool.false_eq_true,if_false]; omega
      · have := short rfl
        simp only [if_true]; omega
    rw [exitUnit,if_pos inRange]
    norm_num at cap
    exact max_le (by linarith) zero_le_one
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp big))]
    unfold exitUnit
    split <;> norm_num

theorem extra_sum {Λ : Type} [Fintype Λ] {a e : Λ → ℚ} {A unit : ℚ}
    (main : ∑ l, a l ≤ A) (l₀ : Λ) (only : ∀ l, l ≠ l₀ → e l = 0)
    (bound : e l₀ ≤ unit) :
    ∑ l, (a l + e l) ≤ A + unit := by
  rw [sum_add_distrib]
  apply add_le_add main
  rw [sum_eq_single_of_mem l₀ (mem_univ _) (fun l _ ne => only l ne)]
  exact bound

#print axioms single_exit
#print axioms extra_sum
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
