import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise
namespace Short2755.Primary.ExactJoint
open Finset
variable {I W J : Type} [Fintype I] [DecidableEq I] [Fintype W]
    [Fintype J] [DecidableEq J]

-- A failed requirement j is the intersection of the failures for every helper.
theorem compress (f : J → I → W → ℚ) (v : I → W → ℚ) :
    (∑ a : I → W, (∏ j, (1 - ∏ i, f j i (a i))) * ∏ i, v i (a i)) =
    ∑ s ∈ (univ : Finset J).powerset, (-1:ℚ)^s.card *
       ∏ i, ∑ w, (∏ j ∈ s, f j i w) * v i w := by
  have e (a : I → W) :
      (∏ j, (1 - ∏ i, f j i (a i))) =
       ∑ s ∈ (univ : Finset J).powerset, (-1:ℚ)^s.card * ∏ j ∈ s, ∏ i, f j i (a i) := by
    simp only [sub_eq_add_neg, add_comm (1:ℚ), prod_add]
    simp [prod_neg]
  simp_rw [e, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_comm (s:=s),prod_mul_distrib,mul_assoc]
#print axioms compress
end Short2755.Primary.ExactJoint
-- Paired import measurement W22.I15.
