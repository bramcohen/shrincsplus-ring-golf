import Uniform2754LightFitsRow

/-! UNTESTED. A row certificate persists when the cap grows: the right side `c * d` of `fitsCharge` is monotone in `c`. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan

/-- UNTESTED. `fitsCharge` for a larger cap. -/
theorem fitsCharge_cap_mono (x w : Nat × Nat) (b c c' : Nat) (hc : c ≤ c')
    (h : fitsCharge x w b c = true) : fitsCharge x w b c' = true := by
  unfold fitsCharge at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  exact Nat.le_trans h (Nat.mul_le_mul_right _ hc)

/-- UNTESTED. `fitsRow` for a larger cap. -/
theorem fitsRow_cap_mono (P : Packed) (q : Nat) (v : Payload) (b : Nat) (i : Fin 3) (c c' : Nat) (hc : c ≤ c')
    (h : fitsRow P q v b i c = true) : fitsRow P q v b i c' = true :=
  fitsCharge_cap_mono _ _ b c c' hc h

#print axioms fitsCharge_cap_mono
#print axioms fitsRow_cap_mono
end Uniform2754.LightNumericBill
