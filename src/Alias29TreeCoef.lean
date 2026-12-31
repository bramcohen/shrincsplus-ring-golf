import Alias29TreePrf
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme
open Pk (bv_ult_eq memEval_eq_of_ne)
open Alias29.Images.Tree (htN)
private theorem add_zero_mod_mul' (a m b : Nat) : a + (0 % m) * b = a := by simp
theorem packHdr0_or_fields (tag kind layer idx1 idx2 hiMask : Nat)
  (htag : tag < 256) (hkind : kind < 16) (hlayer : layer < 16)
  (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hhi : hiMask < 2 ^ 24) :
  ((BitVec.ofNat 64 tag ||| (BitVec.ofNat 64 kind <<< 8)) |||
    (BitVec.ofNat 64 layer <<< 12)) |||
   (BitVec.ofNat 64 idx1 <<< 16) |||
   (BitVec.ofNat 64 idx2 <<< 28) |||
   (BitVec.ofNat 64 hiMask <<< 40) =
   packHdr0 tag kind layer idx1 idx2 0 hiMask := by
 have h1 : BitVec.ofNat 64 tag ||| (BitVec.ofNat 64 kind <<< 8) =
   BitVec.ofNat 64 (tag + kind * 2 ^ 8) :=
  bv_or_shift_eq_add htag (by decide) (by omega)
 have h2 : BitVec.ofNat 64 (tag + kind * 2 ^ 8) ||| (BitVec.ofNat 64 layer <<< 12) =
   BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12) :=
  bv_or_shift_eq_add (by omega) (by decide) (by omega)
 have h3 : BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12) ||| (BitVec.ofNat 64 idx1 <<< 16) =
   BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16) :=
  bv_or_shift_eq_add (by omega) (by decide) (by omega)
 have h4lt : idx2 * 2 ^ 28 < 2 ^ 64 := by
  have ha : idx2 * 2 ^ 28 < 2 ^ 5 * 2 ^ 28 := Nat.mul_lt_mul_of_pos_right hi2 (Nat.pow_pos (by decide))
  have hb : (2 : Nat) ^ 5 * 2 ^ 28 ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
  exact lt_of_lt_of_le ha hb
 have h4 : BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16) ||| (BitVec.ofNat 64 idx2 <<< 28) =
   BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28) :=
  bv_or_shift_eq_add (by omega) (by decide) h4lt
 have h5a : tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28 < 2 ^ 40 := by
  have : tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28 < 2 ^ 33 := by omega
  exact lt_trans this (Nat.pow_lt_pow_right (by decide) (by decide))
 have h5b : hiMask * 2 ^ 40 < 2 ^ 64 := by
  have h64 : (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 := by rw [← pow_add]
  have hmul : hiMask * 2 ^ 40 < 2 ^ 24 * 2 ^ 40 :=
   Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide : 0 < 2))
  linarith
 have h5 := bv_or_shift_eq_add h5a (by decide) h5b
 rw [h1, h2, h3, h4, h5]
 unfold packHdr0
 apply congrArg (BitVec.ofNat 64)
 rw [Nat.mod_eq_of_lt htag, Nat.mod_eq_of_lt hkind, Nat.mod_eq_of_lt hlayer,
  Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hhi, add_zero_mod_mul']
def grpLeaves (l g : Nat) : Nat := min 12 (htN l - 12 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1
def nGrps (l : Nat) : Nat := (htN l + 11) / 12
private def cfA1 : List (BitVec 32) := coefsC.take 13
private def cfA2 : List (BitVec 32) := (coefsC.drop 13).take 1
private def cfA3 : List (BitVec 32) := (coefsC.drop 14).take 25
private def cfE : List (BitVec 32) := (coefsC.drop 70).take 9
shrincs_block cfSymA1 := symRun {} cfA1 0x1000#64 30
shrincs_block cfSymA2 := symRun {} cfA2 0x1000#64 30
shrincs_block cfSymA3 := symRun { noAlias := true } cfA3 0x1000#64 30
shrincs_block cfSymE := symRun {} cfE 0x1000#64 30
end Alias29.Images.FieldTree
