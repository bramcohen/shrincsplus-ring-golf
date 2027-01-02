import ShrinkMaskDigit2752
import Uniform2754PairedLowDigitCore

namespace Alias29.PairLite.Tape.P1.MaskColumns
set_option autoImplicit false

variable {mask q : Nat} {B : Rates}

theorem wide_of_fits
    (h : fits (wideDigit B) (3*(q+1)) = true) :
    wideTest q B (enormous B q) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  have a := List.mem_range.mp hk
  have b := List.mem_range.mp hf
  apply decide_eq_true
  unfold digit enormous
  rw [recover_digit h (by omega)]
  unfold wideDigit
  rw [show (3*k+f)%3 = f by omega, show (3*k+f)/3 = k by omega]
#print axioms wide_of_fits

theorem local_of_fits {x y z k f : Nat}
    (h : fits (localDigit mask B x y z) 18 = true)
    (hx : x < 9) (hy : y < 9) (hz : z < 9) (hk : k < 6) (hf : f < 3) :
    digit (offers mask B x y z) f k =
      if (mask >>> (6*((9*x+y)*9+z)+k)) % 2 = 1 then
        B false f k x y z + 1 else 0 := by
  unfold digit offers
  rw [if_pos ⟨hx,hy,hz⟩, recover_digit h (by omega)]
  simp only [localDigit, show (3*k+f)%3 = f by omega, show (3*k+f)/3 = k by omega]
#print axioms local_of_fits

theorem slice_of_fits {lo n : Nat} (h : fitsSlice mask B lo n = true)
    (bound : lo+n ≤ 9) : test B (offers mask B) lo n = true := by
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro y hy
  apply List.all_eq_true.mpr
  intro z hz
  have hx := List.mem_range.mp hj
  have hj' := List.all_eq_true.mp h j hj
  have hy' := List.all_eq_true.mp hj' y hy
  have ok := List.all_eq_true.mp hy' z hz
  split
  · rfl
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  have e := local_of_fits ok (by omega) (List.mem_range.mp hy) (List.mem_range.mp hz)
    (List.mem_range.mp hk) (List.mem_range.mp hf)
  simp only [e]
  split <;> simp
#print axioms slice_of_fits

theorem coherent_of_fits (h : ∀ x, x < 9 → fitsSlice mask B x 1 = true) :
    coherentCheck (offers mask B) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  apply List.all_eq_true.mpr
  intro z hz
  apply List.all_eq_true.mpr
  intro k hk
  have a := List.mem_range.mp hx
  have b := List.mem_range.mp hy
  have c := List.mem_range.mp hz
  have d := List.mem_range.mp hk
  have col := List.all_eq_true.mp (h x a) 0 (List.mem_range.mpr (by decide))
  have ok := List.all_eq_true.mp (List.all_eq_true.mp col y hy) z hz
  simp only [Nat.add_zero] at ok
  split
  · rename_i he
    apply List.all_eq_true.mpr
    intro f hf
    have h0 := local_of_fits ok a b c d (by decide : 0 < 3)
    have h1 := local_of_fits ok a b c d (List.mem_range.mp hf)
    apply decide_eq_true
    have nz := of_decide_eq_true (show decide (digit (offers mask B x y z) 0 k ≠ 0) = true from he)
    rw [h0] at nz
    rw [h1]
    split <;> simp_all
  · rfl
#print axioms coherent_of_fits

end Alias29.PairLite.Tape.P1.MaskColumns
