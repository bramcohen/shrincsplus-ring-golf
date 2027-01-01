import ShrinkMaskColumns2752

namespace Alias29.PairLite.Tape.P1.MaskColumns
set_option autoImplicit false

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
#print axioms recover_digit

end Alias29.PairLite.Tape.P1.MaskColumns
