import Alias29Rv
import Uniform2752JoinTails
import Uniform2752TopScan
namespace Uniform2752.JoinLabel
open RiscvZkvm.Rv64
set_option autoImplicit false
variable {n w b : ℕ}
def low (w : ℕ) (x : BitVec n) : Fin (2^w) := (x.extractLsb' 0 w).toFin
def lo (x : BitVec n) := x.extractLsb' 0 64
def hi (x : BitVec n) := x.extractLsb' 64 64
theorem low_val (w : ℕ) (x : BitVec n) : (low w x).val = x.toNat % 2^w := by
 change (x.extractLsb' 0 w).toNat = _
 rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
def shift (w : ℕ) := BitVec.ofNat 6 (128-w)
def trim (w : ℕ) (y : Word) := (y <<< (shift w).toNat) >>> (shift w).toNat
theorem trim_val (width : w = 119 ∨ w = 120) (y : Word) :
  (trim w y).toNat = y.toNat % 2^(w-64) := by
 rw [trim, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
  Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
 have sz : 2^64 = 2^(shift w).toNat * 2^(w-64) := by
  rcases width with rfl | rfl <;> rfl
 rw [sz, Nat.mul_comm y.toNat, Nat.mul_mod_mul_left,
  Nat.mul_div_cancel_left _ (by positivity)]
theorem parts (width : w = 119 ∨ w = 120) (x : BitVec n) :
  (low w x).val = (lo x).toNat + 2^64 * (trim w (hi x)).toNat := by
 have h : w - 64 ≤ 64 := by omega
 have mul : 2^w = 2^64 * 2^(w-64) := by rw [← pow_add, Nat.add_sub_of_le (by omega : 64 ≤ w)]
 rw [low_val, trim_val width, lo, hi, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
  Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ h),
  mul, Nat.mod_mul]
def Fits (b : ℕ) := 0 < b ∧ b ≤ 2^19 ∧ 2^64 % b < 256
def divisor (b : ℕ) := BitVec.ofNat 64 b
def weight (b : ℕ) := BitVec.ofNat 64 (2^64 % b)
def compute (w b : ℕ) (x y : Word) :=
 rv64_remu (rv64_remu x (divisor b) + weight b * trim w y) (divisor b)
theorem rem_val (fit : Fits b) (x : Word) :
  (rv64_remu x (divisor b)).toNat = x.toNat % b := by
 have d : (divisor b).toNat = b := by
  rw [divisor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fit.2.1.trans_lt (by decide))]
 have nz : divisor b ≠ 0 := by
  intro e
  rw [e] at d
  exact fit.1.ne d
 rw [rv64_remu, if_neg (by simpa using nz), BitVec.toNat_umod, d]
theorem room (fit : Fits b) (width : w = 119 ∨ w = 120) (x y : Word) :
  x.toNat % b + (2^64 % b) * (trim w y).toNat < 2^64 := by
 have a := (Nat.mod_lt x.toNat fit.1).trans_le fit.2.1
 have c : (trim w y).toNat < 2^56 := by
  rw [trim_val width]
  exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
 have prod := Nat.mul_le_mul (Nat.le_of_lt_succ (show 2^64 % b < 255+1 from fit.2.2)) c.le
 omega
theorem compute_val (fit : Fits b) (width : w = 119 ∨ w = 120) (a : BitVec n) :
  (compute w b (lo a) (hi a)).toNat = (low w a).val % b := by
 have small := room fit width (lo a) (hi a)
 have wc : (weight b).toNat = 2^64 % b := by
  rw [weight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fit.2.2.trans (by decide))]
 rw [compute, rem_val fit, BitVec.toNat_add, rem_val fit, BitVec.toNat_mul, wc,
  Nat.mod_eq_of_lt (by omega : (2^64 % b) * (trim w (hi a)).toNat < 2^64),
  Nat.mod_eq_of_lt small, parts width]
 exact (Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul (Nat.ModEq.refl _))
end Uniform2752.JoinLabel
