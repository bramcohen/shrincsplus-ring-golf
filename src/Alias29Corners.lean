import Alias29Transform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs
namespace Alias29.Transform
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {U : Type} [Fintype U] [DecidableEq U]
def sign (i : Fin 2) : ℚ := if i = 0 then 1 else -1
def corner (b : U → ℕ) (s : U → Fin 2) := fun i => b i + (s i).val
theorem localDelta (a b : ℕ) :
    delta a b = ∑ j : Fin 2, if a = b+j.val then sign j else 0 := by
  rw [Fin.sum_univ_two]
  simp [delta,sign,sub_eq_add_neg]
  split_ifs <;> simp_all

theorem productDelta (a b : U → ℕ) :
    (∏ i, delta (a i) (b i)) =
    ∑ s : U → Fin 2, if a = corner b s then ∏ i, sign (s i) else 0 := by
  simp_rw [localDelta]
  rw [Fintype.prod_sum (κ:=fun _ => Fin 2) (fun i j => if a i = b i+j.val then sign j else 0)]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : a = corner b s
  · rw [if_pos h]
    exact prod_congr rfl fun i _ => if_pos (congrFun h i)
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem corners (n : U → ℕ) (f : (U → ℕ) → ℚ) (b : U → ℕ) :
    coeff n f b = ∑ s : U → Fin 2,
      if corner b s ≤ n then f (corner b s) * ∏ i, sign (s i) else 0 := by
  unfold coeff
  simp_rw [productDelta,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq', inside]
#print axioms corners
end
end Alias29.Transform
-- probe orig003 1231
