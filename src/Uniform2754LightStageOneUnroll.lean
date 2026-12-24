import Uniform2754LightTraceOne

/-! UNTESTED. `stageOneSparse` without its innermost `sumTo`. The `a` range of the stage-one sum is one when `x = 0` and two
otherwise, so `sumTo_one_or_two` gives `g 0 + (if b then 0 else g 1)`, and `stageOneSparse_unroll` writes the stage-one ordinary
sum as the sums over `k` and `x` of the `a = 0` term plus the `a = 1` term when `x` is nonzero. No `sorry`. -/
namespace Uniform2754.LightSixAmount
open Uniform2754.LightCost

theorem sumTo_one_or_two (g : Nat → Nat) (b : Bool) :
    sumTo g (if b = true then 1 else 2) = g 0 + (if b = true then 0 else g 1) := by
  cases b
  · show sumTo g 1 + g 1 = g 0 + g 1
    show (sumTo g 0 + g 0) + g 1 = g 0 + g 1
    rw [sumTo_zero, Nat.zero_add]
  · show sumTo g 0 + g 0 = g 0 + 0
    rw [sumTo_zero, Nat.zero_add, Nat.add_zero]

end Uniform2754.LightSixAmount

namespace Uniform2754.LightInteriorFixed
open Uniform2754.LightCost Uniform2754.LightSixAmount

theorem stageOneSparse_unroll (u : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (base tag : Nat → Nat → Nat → Nat) :
    stageOneSparse u ord base tag =
      sumTo (fun k => sumTo (fun x =>
        ord k x 0 0 0 0 0 * foldedStage u 1 false false k x 0 0 0 0
          (stepPrice 3 (storedMenu base tag (6-1)) k x 0 0 0 0 0) +
        (if x == 0 then 0 else ord k x 0 0 1 0 0 * foldedStage u 1 false false k x 0 0 0 0
          (stepPrice 3 (storedMenu base tag (6-1)) k x 0 0 1 0 0))) (4-k)) 4 := by
  unfold stageOneSparse
  apply sumTo_ext
  intro k _
  apply sumTo_ext
  intro x _
  exact sumTo_one_or_two _ _

#print axioms sumTo_one_or_two
#print axioms stageOneSparse_unroll
end Uniform2754.LightInteriorFixed
