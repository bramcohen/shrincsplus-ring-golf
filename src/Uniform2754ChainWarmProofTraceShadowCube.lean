import Uniform2754ChainWarmProofTraceQuote
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WarmCore.Proposal
set_option exponentiation.threshold 2048

/-- Truncating a packed word to 35 bits can only reduce the exponent. -/
private theorem unpack_le (s z : ℕ) (hz : z < 2^25) :
    amount (s * 2^25 + z) 0 ≤ z * 2^s := by
  let v := s * 2^25 + z
  have hm : v % 2^35 % 2^25 = z := by
    rw [Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^25 ∣ 2^35)]
    dsimp only [v]; rw [Nat.mul_comm s]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  have he : v % 2^35 / 2^25 ≤ s := by
    apply Nat.le_trans (Nat.div_le_div_right (Nat.mod_le _ _))
    dsimp only [v]; rw [Nat.mul_comm s]
    rw [Nat.mul_add_div (by decide : (0:ℕ) < 2^25), Nat.div_eq_of_lt hz, Nat.add_zero]
  unfold amount
  simp only [Nat.mul_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_zero, Nat.div_one]
  change v % 2^35 % 2^25 * 2^(v % 2^35 / 2^25) ≤ _
  rw [hm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)

private theorem mantissa_bound (y : ℕ) :
    (y + (2^(y.log2-24) - 1)) / 2^(y.log2-24) ≤ 2^25 := by
  have h : y < 2^25 * 2^(y.log2-24) := by
    rw [← pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.succ_mul]
  omega

private theorem unpack_encode (x d : ℕ) :
    let y := (x * 2^500 + (d-1)) / d
    let b := 2^(y.log2-24)
    amount (encode x d) 0 ≤ ((y + (b-1))/b)*b := by
  unfold encode
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
  split
  next h =>
    apply le_trans (unpack_le _ _ (by decide : (2:ℕ)^24 < 2^25))
    rw [h, pow_succ _ (_ - 24)]
    exact le_of_eq (by ring)
  next h =>
    exact unpack_le _ _ (lt_of_le_of_ne (mantissa_bound _) h)

/-- The two ceilings together round up by less than one grid spacing.
At the bottom of a binade the preceding spacing would overestimate the
error, so use the integer ceiling alone there. -/
private theorem round_bound (X d : ℕ) (hd : 0 < d) (hX : X = 0 ∨ 2^24*d ≤ X) :
    let y := (X + (d-1)) / d
    let b := 2^(y.log2-24)
    2^24 * (((y + (b-1))/b)*b*d) ≤ (2^24+1)*X := by
  intro y b
  have hy : y*d ≤ X + (d-1) := Nat.div_mul_le_self _ _
  have hb : 0 < b := Nat.two_pow_pos _
  have hz := Nat.div_mul_le_self (y+(b-1)) b
  rcases hX with hX | hX
  · have hz' : y = 0 := Nat.div_eq_of_lt (by omega)
    rw [hz', zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  by_cases low : y ≤ 2^24*b
  · have hle : (y+(b-1))/b*b ≤ y := by
      by_cases small : y.log2 ≤ 24
      · have e : b = 1 := by simp [b, Nat.sub_eq_zero_of_le small]
        simp [e]
      have he : 2^24*b ≤ y := by
        unfold b
        rw [← pow_add, Nat.add_sub_of_le (by omega : 24 ≤ y.log2)]
        exact Nat.log2_self_le (by intro h; simp [h] at small)
      have hdiv : (y+(b-1))/b < 2^24+1 := by
        rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
        omega
      exact (Nat.mul_le_mul_right b (Nat.le_of_lt_succ hdiv)).trans he
    have := (Nat.mul_le_mul_right d hle).trans hy
    omega
  have hbase : 2^24*b*d ≤ X := by
    have := (Nat.mul_le_mul_right d (show 2^24*b+1 ≤ y by omega)).trans hy
    rw [Nat.succ_mul] at this
    omega
  have hstep := Nat.mul_le_mul_right d (show (y+(b-1))/b*b+1 ≤ y+b by omega)
  rw [Nat.succ_mul, Nat.add_mul] at hstep
  rw [Nat.mul_assoc] at hbase
  omega

theorem encode_upper (x d : ℕ) (hd : 0 < d) (hsize : d ≤ 2^476) :
    2^24 * (amount (encode x d) 0 * d) ≤ (2^24+1)*(x*2^500) := by
  have h : x*2^500 = 0 ∨ 2^24*d ≤ x*2^500 := by
    cases x with
    | zero => simp
    | succ n => right; rw [Nat.succ_mul]; omega
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d (unpack_encode x d))).trans
    (round_bound _ _ hd h)

#print axioms encode_upper

/-- The clipped stream only reads rows l ≤ 9. This includes the doubled
denominator of the second arm. -/
theorem den_size {rad l m t : ℕ} (hr : rad ≤ 2025) (hl : l ≤ 9) (hm : m+t ≤ l) :
    2 * den rad l m t ≤ 2^476 := by
  have hp : (16*rad)^l ≤ (16*2025)^9 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 hr) l).trans
      (Nat.pow_le_pow_right (by decide) hl)
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul hr hp)
    (Nat.pow_le_pow_right (by decide : (0:ℕ) < 4096) (hm.trans hl)))).trans (by decide)

def cubeFactor : ℚ := 1 + 1 / 2^24

theorem amount_upper {x d : ℕ} (hd : 0 < d) (hsize : d ≤ 2^476) :
    (amount (encode x d) 0 : ℚ) / 2^500 ≤ cubeFactor * ((x : ℚ) / d) := by
  have h : (2:ℚ)^24 * (↑(amount (encode x d) 0) * (d:ℚ)) ≤
      (2^24+1) * ((x:ℚ)*2^500) := by exact_mod_cast encode_upper x d hd hsize
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  unfold cubeFactor
  field_simp
  linarith

#print axioms den_size
#print axioms amount_upper

end WarmCore.Proposal
