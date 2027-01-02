import Uniform2752LargeFirstReadSimultaneous
import Uniform2752LargeSweepPrices

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X : Type} [Fintype X] [DecidableEq X]

theorem matching_append (left right : List (Root X)) (K : Finset X → ℚ) :
    matchingSum (left ++ right) K = matchingSum right (matchingSum left K) := by
  induction left generalizing K with
  | nil => rfl
  | cons v vs ih => exact ih (v.step K)

theorem mass_nonneg (vs : List (Root X)) : 0 ≤ (vs.map Root.H).prod := by
  induction vs with
  | nil => exact zero_le_one
  | cons v vs ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg v.hh ih

/-- Ordinary roots use separate tail bounds. The distinguished root
uses the simultaneous estimate once, between the two ordinary sums. -/
theorem matching_mixed (left right : List (Root X)) (v : Root X)
    (b inc : X → ℚ) (hb : ∀ x, 0 ≤ b x) (hi : ∀ x, 0 ≤ inc x)
    (before : certified left b)
    (joint : v.simultaneous (finalBase left b) inc)
    (after : certified right (fun x => finalBase left b x + inc x)) (R : Finset X) :
    matchingSum (left ++ v :: right) (plain b) R ≤
      (left.map Root.H).prod * v.H * (right.map Root.H).prod *
        plain (finalBase right (fun x => finalBase left b x + inc x)) R := by
  have nn (x) := (hb x).trans (finalBase_ge left b x)
  rw [matching_append,matchingSum]
  apply matching_aux right _ (fun x => add_nonneg (nn x) (hi x)) after R _
    (mul_nonneg (mass_nonneg left) v.hh)
  intro T
  rw [mul_assoc]
  exact (v.step_le (matchingSum left (plain b)) _ _ (matching_bound left b hb before) T).trans
    (mul_le_mul_of_nonneg_left (v.joint_step _ inc nn joint T) (mass_nonneg left))

#print axioms matching_mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
