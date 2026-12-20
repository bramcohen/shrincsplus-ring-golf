import Uniform2754CarrierSlotCompare

/-! Repetition masks for the top bits and for the low mark counts in
each group of eight consecutive digits. -/
namespace Uniform2754.CarrierSlot.Packed
set_option maxHeartbeats 1800000

def repeatWord (B x n : ℕ) := ((B^n-1)/(B-1))*x

private def series (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+B*series B n

private theorem series_eq {B : ℕ} (h : 1 < B) (n : ℕ) :
    B^n = series B n * (B-1) + 1 := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [pow_succ',ih,series]
    have := Nat.sub_add_cancel (by omega : 1 ≤ B)
    calc
      _ = (B-1+1) + B * series B n * (B-1) := by rw [this]; ring
      _ = _ := by ring

theorem repeat_eq {B : ℕ} (h : 1 < B) (x n : ℕ) :
    repeatWord B x (n+1) = x+B*repeatWord B x n := by
  simp only [repeatWord,series_eq h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega : 0 < B-1)]
  rw [series]
  ring

theorem limb_succ {B x z : ℕ} (h : x < B) (i : ℕ) :
    limb B (x+B*z) (i+1) = limb B z i := by
  rw [limb,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt h,zero_add]
  rfl

theorem limb_repeat {B x : ℕ} (h : 1 < B) (sm : x < B) {n i : ℕ} (hi : i < n) :
    limb B (repeatWord B x n) i = x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [repeat_eq h]
    cases i with
    | zero => simp [limb,Nat.mod_eq_of_lt sm]
    | succ i => rw [limb_succ sm,ih (by omega)]

theorem limb_block {B j k : ℕ} (z : ℕ) (l : ℕ) (hj : j < k) :
    limb B z (j+k*l) = limb B (limb (B^k) z l) j := by
  rw [limb,limb,limb,← pow_mul,pow_add,mul_comm (B^j),← Nat.div_div_eq_div_mul]
  let y := z / B^(k*l)
  have eq : y % B^k / B^j = y / B^j % B^(k-j) := by
    rw [← Nat.mod_mul_right_div_self y (B^j) (B^(k-j)),← pow_add,Nat.add_sub_of_le hj.le]
  rw [eq,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : k-j ≠ 0))]

#print axioms limb_repeat
#print axioms limb_block
end Uniform2754.CarrierSlot.Packed
