import LateDirectBillRun

namespace Uniform2754.LateProduct.Fast.Bank.Run

private def terminalTicks (n bill : Nat) : Nat :=
  upward (bill + 12) (unit n)

theorem charge_terminal_eq (u n bill raw : Nat) :
    charge u 10 n bill raw = unit n * terminalTicks n bill := by
  simp [charge, roundUp, terminalTicks]

/-- Round a positive number of price units up to the frame's integer grid. -/
private def terminalCode (value : Nat) : Nat :=
  if value < 4096 then value else
    let shift := value.log2 - 11
    let mantissa := upward value (2 ^ shift)
    if mantissa = 4096 then (shift + 2) * 2048
    else (shift + 1) * 2048 + (mantissa - 2048)

private theorem upward_le_iff (x d k : Nat) (positive : 0 < d) :
    upward x d ≤ k ↔ x ≤ k * d := by
  rw [upward, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul positive, Nat.succ_mul]
  omega

private theorem decode_grid (q mantissa : Nat) (coarse : 2 ≤ q)
    (lo : 2048 ≤ mantissa) (hi : mantissa < 4096) :
    decode (q * 2048 + (mantissa - 2048)) = mantissa * 2 ^ (q - 1) := by
  have exponent : (q * 2048 + (mantissa - 2048)) >>> 11 = q := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have fraction : (q * 2048 + (mantissa - 2048)) &&& 2047 = mantissa - 2048 := by
    rw [show (2047 : Nat) = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [decode, exponent, if_neg (by omega), fraction, Nat.shiftLeft_eq]
  rw [show 2048 + (mantissa - 2048) = mantissa by omega]

/-- The generated code covers the requested price in units of the installed scale. -/
theorem terminalCode_covers (value : Nat) : value ≤ decode (terminalCode value) := by
  by_cases small : value < 4096
  · have exponent : value >>> 11 < 2 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [terminalCode, if_pos small, decode, if_pos exponent] <;> exact Nat.le_refl _
  · let shift := value.log2 - 11
    let mantissa := upward value (2 ^ shift)
    have below : 2 ^ value.log2 ≤ value := Nat.log2_self_le (by omega)
    have above : value < 2 ^ (value.log2 + 1) := Nat.lt_log2_self
    have wide : 12 ≤ value.log2 := by
      by_contra narrow
      have pow : 2 ^ (value.log2 + 1) ≤ 4096 :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
          (show value.log2 + 1 ≤ 12 by omega)
      omega
    have log : value.log2 = 11 + shift := by dsimp [shift]; omega
    have lower : 2048 * 2 ^ shift ≤ value := by
      rw [log, Nat.pow_add] at below
      exact below
    have upper : value < 4096 * 2 ^ shift := by
      rw [show value.log2 + 1 = 12 + shift by omega, Nat.pow_add] at above
      exact above
    have shiftPositive : 1 ≤ shift := by dsimp [shift]; omega
    have positive := Nat.two_pow_pos shift
    have lo : 2048 ≤ mantissa := by
      change 2048 ≤ (value + (2 ^ shift - 1)) / 2 ^ shift
      apply (Nat.le_div_iff_mul_le positive).mpr
      exact lower.trans (Nat.le_add_right _ _)
    have hi : mantissa ≤ 4096 :=
      (upward_le_iff value (2 ^ shift) 4096 positive).mpr upper.le
    have cover : value ≤ mantissa * 2 ^ shift :=
      (upward_le_iff value (2 ^ shift) mantissa positive).mp le_rfl
    rw [terminalCode, if_neg small]
    change value ≤ decode (if mantissa = 4096 then (shift + 2) * 2048
      else (shift + 1) * 2048 + (mantissa - 2048))
    by_cases full : mantissa = 4096
    · rw [if_pos full]
      change value ≤ decode ((shift + 2) * 2048 + (2048 - 2048))
      rw [decode_grid _ _ (by omega) (by decide) (by decide),
        show shift + 2 - 1 = shift + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
      rw [full] at cover
      omega
    · rw [if_neg full, decode_grid _ _ (by omega) lo (by omega),
        show shift + 1 - 1 = shift by omega]
      exact cover

private def terminalMissing (n a : Nat) (w : State) (i : Bool) : Bool :=
  decide (a = 2 ∨
    (a = 1 ∧ w.z = 4 ∧
      ((n = 7 ∧ w.k = 0 ∧ w.x = 3 ∧ i = false) ∨
        (w.k + w.x + w.z < n ∧
          ((w.k = 0 ∧ w.x = 3) ∨ (4 ≤ w.k + w.x ∧ w.k + w.x ≤ 5))))) ∨
    (a = 3 ∧ w.k = 0 ∧ w.x = 1 ∧ w.tx = 2 ∧
      w.ty = (if w.y = 0 then 0 else 2) ∧ w.tz = (if w.z = 0 then 0 else 2) ∧
      ((w.y + w.z = 4 ∧ 11 ≤ n) ∨ (w.y + w.z = 5 ∧ 14 ≤ n))))

/-- Compute the terminal frame from its installed charges and group directory. -/
def terminalFrame (header : Nat) (K : Directory) (M : Map) (n : Nat) (A : Charges) : Frame :=
  let bill := A.book K M 10 n
  let fine := fun g r i =>
    let j := (header >>> (36*g)) &&& 4095
    let (a, w) := K.row n (j+r)
    if terminalMissing n a w i then 0 else terminalCode (terminalTicks n (bill.fine i a w))
  Frame.computed header fine (fun k i => terminalCode (terminalTicks n (bill.pool i k)))

#print axioms charge_terminal_eq
#print axioms terminalCode_covers

end Uniform2754.LateProduct.Fast.Bank.Run
