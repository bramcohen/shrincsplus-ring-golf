import Uniform2754ChainWarmProofTraceLagHorner
import Uniform2754SmallWide
namespace WarmCore.Intake.Light.Lag.Horner
open Polynomial Uniform2754.Small.Packed
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def radix := 2^width
def address (q L p b e : ℕ) := p + (q+1)*(b+(L+1)*e)
def remaining (q L j : ℕ) := (q+1)*(L+1)*(L+1-j)

theorem trimEq (q L j x : ℕ) :
    trim q L j x = x % radix ^ remaining q L j := by
  unfold trim radix block step remaining
  rw [Nat.shiftLeft_eq,one_mul,←pow_mul]
  simp only [Nat.mul_assoc]

theorem within {q L j p b e : ℕ} (hp : p ≤ q) (hb : b ≤ e) (he : e+j ≤ L) :
    address q L p b e < remaining q L j := by
  have h₁ : b+(L+1)*e < (L+1)*(L+1-j) := by
    have h := Nat.mul_le_mul_left (L+1) (show e+1 ≤ L+1-j by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  have h₂ := Nat.mul_le_mul_left (q+1) h₁
  rw [Nat.mul_succ] at h₂
  unfold address remaining
  rw [Nat.mul_assoc]
  omega

theorem modLimb {R x y n i : ℕ} (h : x % R^n = y % R^n) (hi : i<n) :
    limb R x i = limb R y i := by
  have hd : R^i * R ∣ R^n := by rw [←pow_succ]; exact pow_dvd_pow _ hi
  unfold limb
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mod_of_dvd _ hd,h,
      Nat.mod_mod_of_dvd _ hd,Nat.mod_mul_right_div_self]

theorem readUpper {q L j p b e z : ℕ} {P : ℕ[X]} (hp : p ≤ q) (hb : b ≤ e)
    (he : e+j ≤ L) (fit : P.eval 1 < radix)
    (checked : trim q L j z = trim q L j (P.eval radix)) :
    limb radix z (address q L p b e) = P.coeff (address q L p b e) := by
  rw [trimEq,trimEq] at checked
  rw [modLimb checked (within hp hb he),polynomial_limb _ _ fit]

#print axioms readUpper

theorem weaken {q L j r z w : ℕ} (h : trim q L j z = trim q L j w) (le : j ≤ r) :
    trim q L r z = trim q L r w := by
  rw [trimEq,trimEq] at h ⊢
  have hd : radix ^ remaining q L r ∣ radix ^ remaining q L j :=
    pow_dvd_pow _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left le _))
  rw [←Nat.mod_mod_of_dvd _ hd,h,Nat.mod_mod_of_dvd _ hd]

theorem trimEval {q L j : ℕ} (x : ℕ) :
    trim q L j (trim q L j x) = trim q L j x := by
  simp only [trimEq,Nat.mod_mod]

theorem addEval {q L j x y z w : ℕ} (h : trim q L j x = trim q L j y)
    (g : trim q L j z = trim q L j w) :
    trim q L j (x+z) = trim q L j (y+w) := by
  rw [trimEq,trimEq] at h g ⊢
  rw [Nat.add_mod,h,g,←Nat.add_mod]

theorem mulEval {q L j x y z w : ℕ} (h : trim q L j x = trim q L j y)
    (g : trim q L j z = trim q L j w) :
    trim q L j (x*z) = trim q L j (y*w) := by
  rw [trimEq,trimEq] at h g ⊢
  rw [Nat.mul_mod,h,g,←Nat.mul_mod]
