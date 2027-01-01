import ShrinkMaskCut2752

namespace Alias29.PairLite.Tape.P1.MaskColumns
set_option autoImplicit false

def fitsRows (mask : Nat) (B : Rates) (lo hi : Nat) : Bool :=
  (List.range (hi-lo)).all fun j =>
    (List.range 9).all fun z =>
      fits (localDigit mask B ((lo+j)/9) ((lo+j)%9) z) 18

variable {mask : Nat} {B : Rates} {lo mid hi n : Nat}

theorem rows_join (a : fitsRows mask B lo mid = true)
    (b : fitsRows mask B mid hi = true) : fitsRows mask B lo hi = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have lt := List.mem_range.mp hj
  by_cases h : lo+j < mid
  · exact List.all_eq_true.mp a j (List.mem_range.mpr (by omega))
  · have e := List.all_eq_true.mp b (lo+j-mid) (List.mem_range.mpr (by omega))
    rw [show mid+(lo+j-mid) = lo+j by omega] at e
    exact e
#print axioms rows_join

theorem slice_of_rows (a : fitsRows mask B (9*lo) (9*(lo+n)) = true) :
    fitsSlice mask B lo n = true := by
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro y hy
  have hj' := List.mem_range.mp hj
  have hy' := List.mem_range.mp hy
  have e := List.all_eq_true.mp a (9*j+y) (List.mem_range.mpr (by omega))
  rw [show (9*lo+(9*j+y))/9 = lo+j by omega,
      show (9*lo+(9*j+y))%9 = y by omega] at e
  exact e
#print axioms slice_of_rows

end Alias29.PairLite.Tape.P1.MaskColumns
