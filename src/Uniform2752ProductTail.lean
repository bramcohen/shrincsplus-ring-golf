import Uniform2752ProductScalarFold

namespace Uniform2752ProductTail
open Uniform2754.ChainDetailed.Product Uniform2754.Small.Packed
open Uniform2754.ChainDetailed.Product.CellCommon Uniform2754.ChainCompact
open Uniform2752ProductScalarFold
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable (L : Uniform2754.Small.Packed.Low) (q u v : Nat)

theorem shape_eq (b : Nat) (hb : 2 ≤ b) : shape u b = shape v b := by
  simp only [shape, Uniform2754.Small.Packed.skip, if_neg (show b ≠ 0 by omega),
    if_neg (show b ≠ 1 by omega)]

theorem same_advance (b : Nat) (hb : 5 ≤ b) (T : Line) :
    advance L q u b T = advance L q v b T := by
  have hn : num u b = num v b := by
    simp only [num, if_neg (show b ≠ 0 by omega), if_neg (show ¬ b ≤ 2 by omega),
      if_neg (show b ≠ 3 by omega), if_neg (show b ≠ 4 by omega)]
  have hd : den u b = den v b := by
    simp only [den, if_neg (show ¬ b ≤ 2 by omega), if_neg (show b ≠ 3 by omega),
      if_neg (show b ≠ 4 by omega)]
  simp only [advance, numerator, divisor, yCommonDen, yInt, hn, hd,
    shape_eq u v b (by omega)]

theorem same_stack (d j : Nat) (hj : 5 ≤ j) :
    stack L q u d j = stack L q v d j := by
  induction d generalizing j with
  | zero => simp only [stack]
  | succ d ih =>
    by_cases hjd : j = 10-d
    · subst j
      simp only [stack, if_pos rfl, ih (10-d+1) (by omega), same_advance L q u v _ hj]
    · simp only [stack, if_neg hjd, ih j hj]

def radius (j : Nat) := radii L (stack L q u 11) u j

theorem same_radius (j : Nat) (hj : 4 ≤ j) :
    radius L q u j = radius L q v j := by
  simp only [radius, radii, fullDenom, shape_eq u v j (by omega),
    same_stack L q u v 11 (j+1) (by omega)]

abbrev Quota := Nat → List (Nat × Nat × Nat)

theorem same_raw (A B : Quota) (j : Nat) (hj : 5 ≤ j) (s : Mix.State) :
    rawOffers q u (radius L q u) A j s =
    rawOffers q v (radius L q v) B j s := by
  have ha : alphaOf u j = alphaOf v j := by
    simp only [alphaOf, if_neg (show j ≠ 0 by omega), if_neg (show ¬ j ≤ 2 by omega),
      if_neg (show j ≠ 3 by omega), if_neg (show j ≠ 4 by omega)]
  simp only [rawOffers, selectionNum, ha, if_neg (show j ≠ 3 by omega),
    same_radius L q u v j (by omega)]

theorem same_step (A B : Quota) (E : EdgeBank) (j : Nat) (hj : 5 ≤ j)
    (s : Mix.State) (r : Nat) (V : Uniform2754.ChainDetailed.Page) :
    let X := offersOf q u (radius L q u) A E
    let Y := offersOf q v (radius L q v) B E
    StepHolds V j s r (X.payment j s) (X.items j s) ↔
      StepHolds V j s r (Y.payment j s) (Y.items j s) := by
  have hs : shapeOf u j = shapeOf v j := by
    simp only [shapeOf, if_neg (show j ≠ 1 by omega)]
  simp only [offersOf, same_raw L q u v A B j hj s, hs]

#print axioms shape_eq
#print axioms same_advance
#print axioms same_stack
#print axioms same_radius
#print axioms same_raw
#print axioms same_step

end Uniform2752ProductTail
