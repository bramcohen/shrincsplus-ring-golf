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

end Alias29.PairLite.Tape.P1.MaskColumns
