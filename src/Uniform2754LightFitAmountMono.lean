import Uniform2754LightFitsRow
import Uniform2754LightLoadReceipts

/-! UNTESTED. A row certificate moves down along a smaller amount. For `b > 0` the numerator of `ratio` is the amount `v i (35+b)`; the
denominator, the weight and the stage do not read the payload. The comparison is by `Nat.mul_le_mul_right`, with no division. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

/-- UNTESTED. `fitsCharge` for a smaller numerator over the same denominator. -/
theorem fitsCharge_num_mono (x x' w : Nat × Nat) (b c : Nat) (h1 : x.1 ≤ x'.1) (h2 : x.2 = x'.2)
    (h : fitsCharge x' w b c = true) : fitsCharge x w b c = true := by
  unfold fitsCharge at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  rw [h2]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))) h

/-- UNTESTED. For `b > 0` a row certificate for the payload `w` gives the one for `v` when `v i (35+b) <= w i (35+b)`. -/
theorem fitsRow_of_amount_le (P : Packed) (q : Nat) (v w : Payload) (b : Nat) (hb : 0 < b) (i : Fin 3) (c : Nat)
    (hle : v i (35+b) ≤ w i (35+b)) (h : fitsRow P q w b i c = true) : fitsRow P q v b i c = true := by
  have hb' : b ≠ 0 := by omega
  have e1 : (ratio P q (fixedBill q v) b i).1 = v i (35+b) := by
    unfold ratio; rw [if_neg hb']; try rfl
  have e2 : (ratio P q (fixedBill q w) b i).1 = w i (35+b) := by
    unfold ratio; rw [if_neg hb']; try rfl
  have e3 : (ratio P q (fixedBill q v) b i).2 = (ratio P q (fixedBill q w) b i).2 := by
    unfold ratio; rw [if_neg hb', if_neg hb']; try rfl
  have e4 : (fixedBill q v).weight i = (fixedBill q w).weight i := rfl
  change fitsCharge (ratio P q (fixedBill q v) b i) ((fixedBill q v).weight i) b c = true
  change fitsCharge (ratio P q (fixedBill q w) b i) ((fixedBill q w).weight i) b c = true at h
  rw [e4]
  exact fitsCharge_num_mono _ _ _ b c (by rw [e1, e2]; exact hle) e3 h

#print axioms fitsCharge_num_mono
#print axioms fitsRow_of_amount_le
end Uniform2754.LightNumericBill
