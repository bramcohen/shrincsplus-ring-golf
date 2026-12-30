import Alias29RvTactic
import ShrincsGolf.Statements
import Std.Tactic
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 140000
theorem valid4 (a : Word) (ha : a.toNat < 5265) :
    accessValid ((a <<< (2 : Nat)) + 0xff6000) 4 = true := by
  unfold accessValid rangeValid
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  generalize a.toNat = n at *
  change (n * 4 % 2^64 + 16736256) % 2^64 + 4 ≤ 16777216 ∧
    (n * 4 % 2^64 + 16736256) % 2^64 % 4 = 0
  rw [Nat.mod_eq_of_lt (show n*4 < 2^64 by omega),
      Nat.mod_eq_of_lt (show n*4+16736256 < 2^64 by omega)]
  omega
theorem lutaddr (v : Word) : accessValid ((rv64_remu v 5265 <<< (2 : Nat)) + 0xff6000) 4 = true := by
  exact valid4 (v % 5265) (Nat.mod_lt _ (by decide))
theorem high28 (v : Word) : (rv64_remu v 29 * 10782720).toNat ≤ 301916160 := by
  change ((v % 29)*10782720).toNat ≤ _
  rw [BitVec.toNat_mul, BitVec.toNat_umod]
  have h : v.toNat % (29#64).toNat ≤ 28 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_right _ h)
theorem next28 (a b w : Word) (ha : a.toNat ≤ 301916160) (hb : b.toNat < 2^32) :
    (a + b + ((w >>> (18 : Nat)) &&& 127) + (((w >>> (25 : Nat)) &&& 15)*4992)).toNat ≤ 4600000000 := by
  have h : ((w >>> (18 : Nat)) &&& 127).toNat ≤ 127 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  have g : ((w >>> (25 : Nat)) &&& 15).toNat ≤ 15 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  rw [BitVec.toNat_add]
  refine Nat.le_trans (Nat.mod_le _ _) ?_
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul]
  have m := Nat.add_le_add (Nat.le_trans (Nat.mod_le _ (2^64)) (Nat.add_le_add ha (Nat.le_of_lt hb))) h
  have p := Nat.mul_le_mul_right (4992#64).toNat g
  exact (Nat.add_le_add ((Nat.mod_le _ _).trans m) ((Nat.mod_le _ _).trans p)).trans (by decide)
theorem lower (a b : Word) (ha : a.toNat ≤ 4600000000) (hb : b.toNat ≤ a.toNat) :
    (a-b).toNat ≤ 4600000000 := by
  rw [BitVec.toNat_sub_of_le (show b ≤ a from hb)]; exact (Nat.sub_le ..).trans ha
theorem rowbound (a b y : Word) (ha : a.toNat ≤ 4600000000)
    (hb : 26240 ≤ b.toNat) (hy : y.toNat ≤ 312) :
    (y + rv64_divu a b).toNat ≤ 180000 := by
  have nz : b ≠ 0#64 := by intro h; rw [h] at hb; contradiction
  have d : a.toNat / b.toNat ≤ 4600000000 / 26240 :=
    Nat.le_trans (Nat.div_le_div_right ha) (Nat.div_le_div_left hb (by decide))
  rw [rv64_divu, if_neg (by simpa using nz), BitVec.toNat_add, BitVec.toNat_udiv]
  exact ((Nat.mod_le _ _).trans (Nat.add_le_add hy d)).trans (by decide)
theorem safeMask (a : Word) (ha : a.toNat ≤ 180000) :
    accessValid (((a >>> (6 : Nat)) <<< (3 : Nat)) + 393216) 8 = true := by
  unfold accessValid rangeValid
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  generalize a.toNat = n at *
  change ((n / 64) * 8 % 2^64 + 393216) % 2^64 + 8 ≤ 16777216 ∧
    ((n / 64) * 8 % 2^64 + 393216) % 2^64 % 8 = 0
  rw [Nat.mod_eq_of_lt (show n/64*8 < 2^64 by omega),
      Nat.mod_eq_of_lt (show n/64*8+393216 < 2^64 by omega)]
  omega
theorem safeSlotAux (a : Word) (ha : a.toNat ≤ 92160511) :
    accessValid (((a >>> (6 : Nat)) <<< (3 : Nat)) + 397312) 8 = true := by
  unfold accessValid rangeValid
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  generalize a.toNat = n at *
  change ((n / 64) * 8 % 2^64 + 397312) % 2^64 + 8 ≤ 16777216 ∧
    ((n / 64) * 8 % 2^64 + 397312) % 2^64 % 8 = 0
  rw [Nat.mod_eq_of_lt (show n/64*8 < 2^64 by omega),
      Nat.mod_eq_of_lt (show n/64*8+397312 < 2^64 by omega)]
  omega
theorem safeSlot (a x : Word) (ha : a.toNat ≤ 180000) :
    accessValid (((((a <<< (9 : Nat)) ||| ((x >>> (9 : Nat)) &&& 511)) >>> (6 : Nat)) <<< (3 : Nat)) + 397312) 8 = true := by
  have h : ((a <<< (9 : Nat)) ||| ((x >>> (9 : Nat)) &&& 511)).toNat ≤ 92160511 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and]
    have hb : (x >>> (9 : Nat)).toNat &&& (511 : Word).toNat ≤ 511 := Nat.and_le_right
    have small : a.toNat <<< 9 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
    rw [Nat.mod_eq_of_lt small, ← Nat.shiftLeft_add_eq_or_of_lt (i:=9) (Nat.lt_succ_of_le hb),
        Nat.shiftLeft_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) hb
  exact safeSlotAux _ h
end Alias29.Images.Hot
