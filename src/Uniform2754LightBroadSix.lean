import Uniform2754LightBroadHighPair
import Uniform2754LightMatrixChecks

/-! UNTESTED. Test all six broad bank slots using three pairs.
The narrow branch preserves the independent second output side. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightMode

def broadSix (M : Bank) (u b e l : Nat) : Bool :=
  let low := broadLowPair u b e l (2^768) 22272 (28-e-l)
  let high := broadHighPair u b e l (2^768) 22272 (28-e-l)
  let f := high false
  let g := high true
  M e l 0 == low.1 && M e l 1 == low.2 &&
    M e l 2 == f.1 && M e l 3 == f.2 &&
    M e l 4 == g.1 && M e l 5 == g.2

theorem broadSix_eq (M : Bank) (u b e l : Nat) (wide : ¬ e+l ≤ 5) :
    broadSix M u b e l = splitCheck M u b e l := by
  simp only [broadSix, broadLowPair_eq, broadHighPair_eq, splitCheck, six,
    value, if_neg wide, Bool.and_true] <;> rfl

#print axioms broadSix_eq
end Uniform2754.LightMatrixBank
