import Uniform2754CarrierPacked

/-! Check an entire rectangle of coefficients with a single comparison of
packed integers and a guard-bit test on the exact residual. -/
namespace Uniform2754.CarrierPacked
set_option maxHeartbeats 1200000
def base (b : ℕ) := 2^(b+1)
def limb (b v i : ℕ) := v / base b ^ i % base b

def guard (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => base b * guard b n + 2^b

theorem base_pos (b : ℕ) : 0 < base b := by
  unfold base
  exact Nat.pow_pos (by decide)

theorem hit (b n i : ℕ) (hi : i < n) :
    (guard b n).testBit ((b+1)*i+b) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have p : 2^b < 2^(b+1) := by
      rw [pow_succ]
      have : 0 < 2^b := Nat.pow_pos (by decide)
      omega
    rw [guard,base,Nat.testBit_two_pow_mul_add _ p]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ,if_neg (by omega),show (b+1)*i+(b+1)+b-(b+1)=(b+1)*i+b by omega]
      exact ih i (by omega)

theorem small_limb {b n v : ℕ} (clear : v &&& guard b n = 0) (i : ℕ) (hi : i < n) :
    limb b v i < 2^b := by
  have z := congrArg (fun a : ℕ => a.testBit ((b+1)*i+b)) clear
  simp only [Nat.testBit_and,hit b n i hi,Bool.and_true] at z
  have off : (limb b v i).testBit b = false := by
    rw [limb,base,← pow_mul,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
      ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,z]
    simp
  rw [Nat.testBit_eq_decide_div_mod_eq] at off
  have bound : limb b v i / 2^b < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),mul_comm,← pow_succ]
    exact Nat.mod_lt _ (base_pos b)
  simp at off
  have zero : limb b v i / 2^b < 1 := by omega
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),one_mul] at zero
  omega

theorem add_limb {b n x y : ℕ}
    (hx : ∀ i < n, limb b x i < 2^b) (hy : ∀ i < n, limb b y i < 2^b)
    (i : ℕ) (hi : i < n) : limb b (x+y) i = limb b x i + limb b y i := by
  have small (j) (hj : j < n) : x / base b^j % base b + y / base b^j % base b < base b := by
    have u := hx j hj
    have v := hy j hj
    change limb b x j + limb b y j < 2^(b+1)
    rw [pow_succ]
    omega
  have div : (x+y) / base b^i = x / base b^i + y / base b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),Nat.add_div (base_pos b),
          if_neg (not_le.mpr (small i (by omega))),add_zero,Nat.div_div_eq_div_mul,
          Nat.div_div_eq_div_mul]
  unfold limb
  rw [div,Nat.add_mod,Nat.mod_eq_of_lt (small i hi)]

def accepts (b n x upper : ℕ) : Bool :=
  decide (x ≤ upper) && ((x ||| (upper-x)) &&& guard b n == 0)

theorem accepted {b n x upper : ℕ} (ok : accepts b n x upper = true) (i : ℕ) (hi : i < n) :
    limb b x i ≤ limb b upper i := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have clear : x &&& guard b n = 0 ∧ (upper-x) &&& guard b n = 0 := by
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
      have h := congrArg (fun v : ℕ => v.testBit j) ok.2 <;>
      simp only [Nat.testBit_or,Nat.testBit_and] at h ⊢ <;> grind
  have e := add_limb (small_limb clear.1) (small_limb clear.2) i hi
  rw [Nat.add_sub_of_le ok.1] at e
  omega

def mask (b n : ℕ) := 2^b * (base b ^ n - 1) / (base b - 1)

theorem mask_eq (b n : ℕ) : mask b n = guard b n := by
  have h : 1 < base b := by
    rw [base,pow_succ]
    have : 0 < 2^b := Nat.pow_pos (by decide)
    omega
  apply Nat.div_eq_of_eq_mul_left (by omega : 0 < base b - 1)
  induction n with
  | zero => simp [guard]
  | succ n ih =>
    have e : base b ^ (n+1) - 1 = base b * (base b ^ n - 1) + (base b - 1) := by
      have p : 0 < base b ^ n := Nat.pow_pos (base_pos b)
      have q := Nat.mul_le_mul_left (base b) (show 1 ≤ base b ^ n from p)
      rw [pow_succ', Nat.mul_sub, mul_one]
      rw [mul_one] at q
      omega
    rw [e,mul_add,mul_left_comm (2^b),ih,guard,add_mul,mul_assoc]

theorem digit_eq (b L v i j : ℕ) (hj : j < L) :
    digit (base b) L v i j = limb b v (L*i+j) := by
  have e : base b ^ L = base b ^ j * base b ^ (L-j) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [digit,← pow_mul,e,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,
    Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),← pow_add,limb]

def check (b n x upper : ℕ) : Bool :=
  decide (x ≤ upper) && ((x ||| (upper-x)) &&& mask b n == 0)

theorem cert {b L : ℕ} {P Q : Bi}
    (hp : atXY P 1 1 < base b) (hq : atXY Q 1 1 < base b)
    (op : atXY P 1 (base b) < base b^L) (oq : atXY Q 1 (base b) < base b^L)
    {n : ℕ} (ok : check b n (atXY P (base b^L) (base b)) (atXY Q (base b^L) (base b)) = true)
    (i j : ℕ) (hj : j < L) (hij : L*i+j < n) :
    (P.coeff i).coeff j ≤ (Q.coeff i).coeff j := by
  rw [check,mask_eq] at ok
  rw [← decode P _ _ hp op,← decode Q _ _ hq oq,digit_eq _ _ _ _ _ hj,digit_eq _ _ _ _ _ hj]
  exact accepted ok _ hij

#print axioms cert
end Uniform2754.CarrierPacked

namespace Uniform2754.CarrierPacked

/-- Regression test at the largest two-roll tier. -/
theorem example55 (i j : ℕ) (hi : i < 56) (hj : j < 56) :
    ((moments 10 20 15 10).coeff i).coeff j ≤
    ((moments 10 35 0 10).coeff i).coeff j := by
  apply cert (b := 175) (L := 56) (n := 56*56) _ _ _ _ _ i j hj (by omega)
  all_goals simp only [eval_moments]
  all_goals decide +kernel

#print axioms example55
end Uniform2754.CarrierPacked
