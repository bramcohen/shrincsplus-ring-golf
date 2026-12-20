import Uniform2754CarrierSlotMask

/-! Select all digits whose mark count is at most the available load.
The other digits are zeroed before the subtraction. -/
namespace Uniform2754.CarrierSlot.Packed
set_option maxHeartbeats 2400000

abbrev radix : ℕ := 2^224
abbrev half : ℕ := 2^223

def active (k : ℕ) := repeatWord (radix^8) (radix^min 8 (k+1)-1) 64
def high := repeatWord radix half 512

def allPaid (k z y : ℕ) : Bool :=
  let x := z &&& active k
  decide (x ≤ y) && ((y-x) &&& high == 0)

theorem ones {B : ℕ} (h : 1 < B) (n : ℕ) :
    B^n - 1 = repeatWord B (B-1) n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    rw [repeat_eq h,← ih,pow_succ']
    have le : 0 < B^n := pow_pos (by omega) _
    rw [Nat.mul_sub_left_distrib,mul_one]
    have ge := Nat.mul_le_mul_left B (show 1 ≤ B^n from le)
    rw [mul_one] at ge
    omega

theorem active_digit (k : ℕ) (i : Index) (hj : i.1 < 8)
    (he : i.2.1 < 8) (hl : i.2.2 < 8) (ok : i.1 ≤ k) :
    limb radix (active k) (pos i) = radix-1 := by
  have hB : 1 < radix := by decide
  have small : radix^min 8 (k+1)-1 < radix^8 := by
    have le := Nat.pow_le_pow_right (by omega : 0 < radix) (min_le_left 8 (k+1))
    have big : 0 < radix^8 := by positivity
    omega
  rw [show pos i = i.1 + 8*(i.2.1 + 8*i.2.2) by unfold pos; omega,
    limb_block _ _ hj,active,limb_repeat (by decide : 1 < radix^8) small (by omega),
    ones hB,limb_repeat hB (by omega) (by omega)]

theorem allPaid_le {k z y : ℕ} (paid : allPaid k z y = true) (i : Index)
    (hj : i.1 < 8) (he : i.2.1 < 8) (hl : i.2.2 < 8) (ok : i.1 ≤ k)
    (small : read radix z i < half) : read radix z i ≤ read radix y i := by
  simp only [allPaid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at paid
  have eq : limb radix (z &&& active k) (pos i) = read radix z i := by
    rw [limb_and,active_digit k i hj he hl ok,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < radix))
  have top : limb radix high (pos i) = half :=
    limb_repeat (by decide : 1 < radix) (by decide) (by unfold pos; omega)
  rw [← eq]
  exact limb_le (w:=223) (by rwa [eq]) paid.1 paid.2 top

#print axioms allPaid_le
end Uniform2754.CarrierSlot.Packed
