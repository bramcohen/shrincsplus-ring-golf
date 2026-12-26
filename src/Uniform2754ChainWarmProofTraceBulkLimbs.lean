import Uniform2754ChainWarmProofTraceBulkPlace
namespace WarmCore.Intake.Light.Bulk
open Token
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

abbrev digitAt (x j : Nat) := Bits.part 1024 x j

theorem digit_eq (x j : Nat) : digitAt x j = x / large^j % large := by
  rw [digitAt,Bits.part,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rfl

theorem positive : 0 < large := Nat.two_pow_pos _

theorem digits (x j : Nat) :
    x = x%large^j + (digitAt x j + (x / large^j / large)*large)*large^j := by
  rw [digit_eq,Nat.mul_comm _ large,Nat.mod_add_div,Nat.mul_comm _ (large^j),Nat.mod_add_div]

theorem splitMod (x j : Nat) :
    x % large^(j+1) = x%large^j + digitAt x j * large^j := by
  conv => lhs; rw [digits x j,Nat.add_mul,Nat.mul_assoc _ large,Nat.mul_comm large (large^j),
    ←Nat.pow_succ,←Nat.add_assoc,Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  rw [Nat.pow_succ,Nat.mul_comm _ large]
  apply Nat.lt_of_lt_of_le
    (Nat.add_lt_add_right (Nat.mod_lt x (Nat.pow_pos positive)) (digitAt x j * large^j))
  rw [Nat.add_comm,←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by rw [digit_eq]; exact Nat.mod_lt _ positive)

theorem bounded_digit (x j m : Nat) (h : ∀ i, i ≤ j → digitAt x i < m) :
    Place j x (digitAt x j) m := by
  refine ⟨Nat.le_of_lt (h j (Nat.le_refl _)),_,_,digits x j,?_⟩
  cases j with
  | zero => simp [Nat.mod_one]
  | succ j =>
    rw [splitMod,Nat.pow_succ,←Nat.mul_assoc m]
    apply Nat.mul_le_mul_right
    apply Nat.le_trans (Nat.add_le_add_right
      (Nat.le_of_lt (Nat.mod_lt x (Nat.pow_pos positive))) (digitAt x j * large^j))
    rw [Nat.add_comm,←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (h j (by omega))

theorem and_digit (x y j : Nat) :
    digitAt (x &&& y) j = digitAt x j &&& digitAt y j := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [digitAt,Bits.bit,Nat.testBit_and]
  cases decide (i<1024) <;> simp

theorem mod_flags (x j : Nat) (h : ∀ i, i < j → digitAt x i ≤ 1) :
    x%large^j * (large-1) < large^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have z := ih (fun i hi => h i (by omega))
    rw [splitMod,Nat.add_mul,Nat.pow_succ]
    have e := Nat.mul_le_mul_right (large-1) (Nat.mul_le_mul_right (large^j) (h j (by omega)))
    rw [Nat.one_mul,Nat.mul_sub (large^j),Nat.mul_one] at e
    have k := Nat.mul_le_mul_left (large^j) positive
    rw [Nat.mul_one] at k
    omega

theorem expand_digit (x j w : Nat) (hw : w < large) (h : ∀ i, i ≤ j → digitAt x i ≤ 1) :
    digitAt (x*w) j = digitAt x j * w := by
  have z := mod_flags x j (fun i hi => h i (by omega))
  have u := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (x%large^j) (show w ≤ large-1 by omega)) z
  have d := digits x j
  have e : x*w = x%large^j * w +
      (digitAt x j * w + x / large^j / large * w * large)*large^j := by
    conv => lhs; rw [d]
    rw [Nat.add_mul,Nat.mul_right_comm _ (large^j) w,Nat.add_mul _ _ w,
      Nat.mul_right_comm _ large w]
  have a := Nat.mul_le_mul_right w (h j (by omega))
  rw [Nat.one_mul] at a
  have b : digitAt x j * w < large := Nat.lt_of_le_of_lt a hw
  rw [digit_eq (x*w),e,Nat.add_mul_div_right _ _ (Nat.pow_pos positive),
    Nat.div_eq_of_lt u,Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]

theorem masked (x j : Nat) :
    digitAt x j &&& (large-1) = digitAt x j := by
  rw [digit_eq]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 1024).trans (Nat.mod_mod _ _)

#print axioms expand_digit
end WarmCore.Intake.Light.Bulk
