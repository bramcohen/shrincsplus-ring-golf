import ShrinkMaskTests2752

namespace Alias29.PairLite.Tape.P1.MaskColumns
set_option autoImplicit false

theorem fits_at {mask : Nat} {B : Rates} {lo n : Nat}
    (h : fitsSlice mask B lo n = true) (x : Nat) (hl : lo ≤ x) (hu : x < lo+n) :
    fitsSlice mask B x 1 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [show lo + (x-lo) = x+j by omega] at e
  exact e
#print axioms fits_at


theorem fits_merge {mask : Nat} {B : Rates} {lo a b : Nat}
    (ha : fitsSlice mask B lo a = true) (hb : fitsSlice mask B (lo + a) b = true) :
    fitsSlice mask B lo (a + b) = true := by
  unfold fitsSlice at *
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < a
  · exact List.all_eq_true.mp ha j (List.mem_range.mpr h)
  · have e := List.all_eq_true.mp hb (j - a) (List.mem_range.mpr (by omega))
    rwa [show lo + a + (j - a) = lo + j by omega] at e
#print axioms fits_merge

theorem coherent_of_all {mask : Nat} {B : Rates}
    (h : fitsSlice mask B 0 9 = true) : coherentCheck (offers mask B) = true :=
  coherent_of_fits (fun x hx => fits_at h x (Nat.zero_le _) (by omega))
#print axioms coherent_of_all

abbrev F (m : Nat) (B : Rates) (a b : Nat) := fitsSlice m B a b = true
abbrev P {m : Nat} {B : Rates} {lo n : Nat} (h : fitsSlice m B lo n = true)
    (ok : lo + n ≤ 9 := by decide) : test B (offers m B) lo n = true :=
  slice_of_fits h ok
abbrev M {m : Nat} {B : Rates} {lo a b : Nat} := @fits_merge m B lo a b

end Alias29.PairLite.Tape.P1.MaskColumns
