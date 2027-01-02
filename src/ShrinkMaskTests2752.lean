import ShrinkMaskColumns2752
import Uniform2754PairedLowDigitCore

namespace Alias29.PairLite.Tape.P1.MaskColumns
set_option autoImplicit false


section
theorem pack_low (d : Nat → Nat) (n : Nat) :
    pack d (n+1) = d 0 + pack (fun j => d (j+1)) n * 2^208 := by
  induction n with
  | zero => simp [pack, Nat.shiftLeft_eq]
  | succ n ih =>
    have hp : pack (fun j => d (j+1)) (n+1) =
        pack (fun j => d (j+1)) n + (d (n+1) <<< (208*n)) := by rfl
    rw [pack, ih, hp, Nat.add_mul, Nat.add_assoc]
    simp only [Nat.shiftLeft_eq, Nat.mul_succ 208 n, Nat.pow_add, Nat.mul_assoc]
#print axioms pack_low

theorem recover_digit {d : Nat → Nat} {n i : Nat}
    (h : fits d n = true) (hi : i < n) :
    (pack d n >>> (208*i)) % 2^208 = d i := by
  induction n generalizing d i with
  | zero => omega
  | succ n ih =>
    have small (j : Nat) (hj : j < n+1) : d j < 2^208 :=
      of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))
    rw [pack_low, Nat.shiftRight_eq_div_pow]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (small 0 (by omega))]
    | succ i =>
      have ht : fits (fun j => d (j+1)) n = true := by
        apply List.all_eq_true.mpr
        intro j hj
        exact decide_eq_true (small (j+1) (Nat.succ_lt_succ (List.mem_range.mp hj)))
      have step := ih ht (Nat.lt_of_succ_lt_succ hi)
      rw [Nat.shiftRight_eq_div_pow] at step
      rw [Nat.mul_succ 208 i, Nat.add_comm (208*i), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2^208),
        Nat.div_eq_of_lt (small 0 (by omega)), Nat.zero_add]
      exact step
end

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

end Alias29.PairLite.Tape.P1.MaskColumns
