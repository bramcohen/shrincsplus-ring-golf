import Uniform2754LightFitPositive
import Uniform2754LightRootFields

/-! UNTESTED. The positive rows of the load three payload `threeFields raw hits amount` read only the one amount `amount b i`: the raw base
values and the folded hits do not enter. `initialPayload p` is `threeFields (rawFields f) (foldedHits f) (traceAmount ...)` by definition, so
these apply to it directly. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

/-- UNTESTED. The entry of `threeFields` at `35+b`, `b >= 1`, is the amount. -/
theorem threeFields_amount (raw hits : Payload) (amount : Nat → Fin 3 → Nat) (b : Nat) (hb : 1 ≤ b) (i : Fin 3) :
    threeFields raw hits amount i (35+b) = amount b i := by
  unfold threeFields
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- UNTESTED. A positive row certificate of `threeFields` is the certificate of any payload carrying the same amount. -/
theorem fitsRow_threeFields_eq (P : Packed) (q : Nat) (raw hits : Payload) (amount : Nat → Fin 3 → Nat) (w : Payload)
    (b : Nat) (hb : 1 ≤ b) (i : Fin 3) (c : Nat) (h : amount b i = w i (35+b)) :
    fitsRow P q (threeFields raw hits amount) b i c = fitsRow P q w b i c :=
  fitsRow_positive_eq P q _ w b hb i c (by rw [threeFields_amount raw hits amount b hb i]; exact h)

/-- UNTESTED. The one direction with an upper bound: a smaller amount keeps the certificate. -/
theorem fitsRow_threeFields_le (P : Packed) (q : Nat) (raw hits : Payload) (amount : Nat → Fin 3 → Nat) (w : Payload)
    (b : Nat) (hb : 1 ≤ b) (i : Fin 3) (c : Nat) (h : amount b i ≤ w i (35+b))
    (hw : fitsRow P q w b i c = true) : fitsRow P q (threeFields raw hits amount) b i c = true :=
  fitsRow_of_amount_le P q _ w b hb i c (by rw [threeFields_amount raw hits amount b hb i]; exact h) hw

#print axioms threeFields_amount
#print axioms fitsRow_threeFields_eq
#print axioms fitsRow_threeFields_le
end Uniform2754.LightNumericBill
