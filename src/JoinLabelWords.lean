import Alias29Rv
import Uniform2752JoinTails
import Uniform2752TopScan

/-! Section 3.2. Reduce the 119- or 120-bit low field at a join
using two 64-bit words. The upper word can contain unrelated data.
In particular the six-bit label at the fourth HT3 level is modulo 56. -/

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

/-- The high digit in a packed node is irrelevant to the low field.
Equality of nodes implies equal fields, even if the high digits can vary. -/
theorem low_packed (width : w ≤ 129) (a : BitVec 256) (digit : ℕ) :
    low w (BitVec.ofNat 129 ((low w a).val + digit * 2^w)) = low w a := by
  apply Fin.ext
  rw [low_val, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ width),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (low w a).isLt]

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

/-- The upper word is multiplied by the residue of 2^64. -/
def Fits (b : ℕ) := 0 < b ∧ b ≤ 2^19 ∧ 2^64 % b < 256

theorem lower (i : Fin 3) (d : Fin 8) : Fits ((JoinTails.moduli i).get d) := by
  fin_cases i <;> fin_cases d <;> unfold Fits <;> decide +kernel

theorem top (i : Top.Site) : Fits (Top.spec i).modulus := by
  unfold Top.spec Top.row
  split_ifs <;> unfold Fits <;> decide +kernel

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

/-- Even before the final reduction the sum fits in one word. -/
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

def label (fit : Fits b) (width : w = 119 ∨ w = 120) (a : BitVec n) : Fin b :=
  ⟨(compute w b (lo a) (hi a)).toNat, by rw [compute_val fit width]; exact Nat.mod_lt _ fit.1⟩

theorem top_label (i : Top.Site) (width : w = 119 ∨ w = 120) (a : BitVec 129) :
    label (top i) width a = Top.residue (Top.schedule i).1.1 (low w a) :=
  Fin.ext (compute_val (top i) width a)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- All HT3 positions except heap indices 8 through 15 admit a
one-word mask. The exceptional level uses a six-bit label. -/
theorem top_modulus : ∀ i : Top.Site,
    let j := i.val + 1
    if 8 ≤ j ∧ j < 16 then (Top.spec i).modulus = 56
    else ∃ d : Fin 20, (Top.spec i).modulus = 2^d.val := by decide +kernel

theorem masked {d : ℕ} (hd : d ≤ 19) (hw : d ≤ w) (a : BitVec n) :
    (lo a &&& BitVec.ofNat 64 (2^d - 1)).toNat = (low w a).val % 2^d := by
  have d64 : d ≤ 64 := by omega
  have lim : 2^d - 1 < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) d64
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lim,
    Nat.and_two_pow_sub_one_eq_mod, lo, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ d64), low_val, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hw)]

#print axioms top_modulus
#print axioms masked
#print axioms low_packed
#print axioms lower
#print axioms top_label
end Uniform2752.JoinLabel
