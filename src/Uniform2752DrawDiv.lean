import Uniform2752Search

/-! Fixed-width arithmetic for the low 144 bits of a hypertree answer.

Use the reciprocal scale of `htBarrettM` in Alias29JointWord, with the
2,752 census moduli. Only the high 64 bits of the 144-bit input enter
the quotient estimate. Even with this truncation, one correction suffices
over the entire input range, including answers beyond the offer cutoff. -/

namespace Uniform2752.CountScreen.Draw
open Uniform2753.CountScreen.Rates (hits)

def assemble (lo mid hi : BitVec 64) : BitVec 144 :=
  hi.setWidth 16 ++ mid ++ lo

def read (a : BitVec 256) :=
  assemble (a.extractLsb' 0 64) (a.extractLsb' 64 64) (a.extractLsb' 128 64)

theorem read_eq (a : BitVec 256) : read a = a.extractLsb' 0 144 := by
  unfold read assemble
  rw [BitVec.setWidth_extractLsb'_of_le (by decide : 16 ≤ 64),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

theorem read_toNat (a : BitVec 256) : (read a).toNat = a.toNat % 2^144 := by
  rw [read_eq, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- The reciprocal, quotient, rank, carry and cutoff fit their respective
widths. The cutoff is in quotient units. -/
theorem widths : ∀ l < 4,
    0 < newNX l ∧ 2^175 / newNX l < 2^64 ∧ 2^144 ≤ 2^33 * newNX l ∧
    newNX l < 2^112 ∧ 0 < newCT l ∧ newCT l < 2^16 ∧ hits * newCT l < 2^33 := by
  decide +kernel

def reciprocal (l : ℕ) := BitVec.ofNat 64 (2^175 / newNX l)

def mulHigh (a b : BitVec 64) : BitVec 64 :=
  (a.setWidth 128 * b.setWidth 128).extractLsb' 64 64

def estimate (l : ℕ) (x : BitVec 144) :=
  mulHigh (x.extractLsb' 80 64) (reciprocal l) >>> (31 : ℕ)

theorem mulHigh_eq (a b : BitVec 64) :
    (mulHigh a b).toNat = a.toNat * b.toNat / 2^64 := by
  have ha : (a.setWidth 128).toNat = a.toNat :=
    (BitVec.toNat_setWidth ..).trans (Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le (by decide)))
  have hb : (b.setWidth 128).toNat = b.toNat :=
    (BitVec.toNat_setWidth ..).trans (Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le (by decide)))
  have h : a.toNat * b.toNat < 2^128 := BitVec.toNat_mul_toNat_lt
  have high : a.toNat * b.toNat / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
  rw [mulHigh, BitVec.extractLsb'_toNat, BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt high]

theorem estimate_bounds {l : ℕ} (hl : l < 4) (x : BitVec 144) :
    (estimate l x).toNat ≤ x.toNat / newNX l ∧
    x.toNat / newNX l ≤ (estimate l x).toNat + 1 := by
  have hx := x.isLt
  have high : x.toNat / 2^80 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
  rw [estimate, BitVec.toNat_ushiftRight, mulHigh_eq, BitVec.extractLsb'_toNat,
    reciprocal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (widths l hl).2.1,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt high,
    Nat.div_div_eq_div_mul]
  have h : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [newNX, data] <;> omega

/-- Subtract the estimated multiple, then correct if the remainder
still includes one whole rank space. -/
def divide (l : ℕ) (x : BitVec 144) : BitVec 64 × BitVec 144 :=
  let q := estimate l x
  let n := BitVec.ofNat 144 (newNX l)
  let r := x - q.setWidth 144 * n
  if r < n then (q, r) else (q + 1, r - n)

theorem divide_eq {l : ℕ} (hl : l < 4) (x : BitVec 144) :
    (divide l x).1.toNat = x.toNat / newNX l ∧
    (divide l x).2.toNat = x.toNat % newNX l := by
  obtain ⟨hn, _, bound, size, _⟩ := widths l hl
  obtain ⟨lo, hi⟩ := estimate_bounds hl x
  let q := estimate l x
  let n := BitVec.ofNat 144 (newNX l)
  let r := x - q.setWidth 144 * n
  have nn : n.toNat = newNX l :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  have le : q.toNat * newNX l ≤ x.toNat := (Nat.le_div_iff_mul_le hn).mp lo
  have prod : (q.setWidth 144 * n).toNat = q.toNat * newNX l := by
    rw [BitVec.toNat_mul, nn, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le (by decide : 64 ≤ 144)),
      Nat.mod_eq_of_lt (le.trans_lt x.isLt)]
  have rest : r.toNat = x.toNat - q.toNat * newNX l := by
    unfold r
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (prod.trans_le le)), prod]
  have hq : x.toNat / newNX l < 2^33 := (Nat.div_lt_iff_lt_mul hn).mpr (x.isLt.trans_le bound)
  have e : x.toNat / newNX l = q.toNat ∨ x.toNat / newNX l = q.toNat + 1 := by
    change q.toNat ≤ _ at lo
    change _ ≤ q.toNat + 1 at hi
    omega
  have b := Nat.mod_lt x.toNat hn
  have s := Nat.mod_add_div' x.toNat (newNX l)
  change (if r < n then (q, r) else (q + 1, r - n)).1.toNat = _ ∧
    (if r < n then (q, r) else (q + 1, r - n)).2.toNat = _
  rcases e with e | e
  · rw [e] at s
    have h : r < n := BitVec.lt_def.mpr (by omega)
    rw [if_pos h, e]
    exact ⟨rfl, by dsimp only; omega⟩
  · rw [e, Nat.add_mul, one_mul] at s
    have h : n ≤ r := BitVec.le_def.mpr (by omega)
    have no : ¬ r < n := fun lt => (BitVec.lt_def.mp lt).not_ge (BitVec.le_def.mp h)
    rw [if_neg no, e]
    dsimp only
    have fits : q.toNat + (1 : BitVec 64).toNat < 2^64 := by
      change q.toNat + 1 < 2^64
      omega
    rw [BitVec.toNat_add_of_lt fits, BitVec.toNat_sub_of_le h]
    exact ⟨rfl, by omega⟩

#print axioms read_eq
#print axioms read_toNat
#print axioms widths
#print axioms mulHigh_eq
#print axioms estimate_bounds
#print axioms divide_eq
end Uniform2752.CountScreen.Draw
