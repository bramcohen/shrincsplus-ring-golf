import Alias29TreeDouble

/-! UNTESTED. A replay query `wireRep` carries its 256-bit argument in words 2 to 5, four 64-bit limbs, for every
kind, address and step; reading them back recovers the argument, so two replay queries with the same header
arguments are equal only for equal arguments. The second leaf query `wireLeaf2` is one instance. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Word 2+k of a replay query is limb k of its argument, for k below 4. -/
theorem wireRep_limb (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) {k : Nat} (hk : k < 4) :
    unpackWord (wireRep kind layer word1 idx1 idx2 j x).2 (2 + k) = x.extractLsb' (64 * k) 64 := by
  unfold wireRep
  rw [query_word 1 (by decide) _ (by omega)]
  interval_cases k <;> simp

/-- UNTESTED. Equal replay queries with the same header arguments carry equal arguments. -/
theorem wireRep_arg_eq (kind layer word1 idx1 idx2 j : Nat) {x y : BitVec 256}
    (h : wireRep kind layer word1 idx1 idx2 j x = wireRep kind layer word1 idx1 idx2 j y) : x = y := by
  have e (k : Nat) (hk : k < 4) : x.extractLsb' (64 * k) 64 = y.extractLsb' (64 * k) 64 := by
    rw [← wireRep_limb kind layer word1 idx1 idx2 j x hk, ← wireRep_limb kind layer word1 idx1 idx2 j y hk, h]
  have a0 := congrArg BitVec.toNat (e 0 (by omega))
  have a1 := congrArg BitVec.toNat (e 1 (by omega))
  have a2 := congrArg BitVec.toNat (e 2 (by omega))
  have a3 := congrArg BitVec.toNat (e 3 (by omega))
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at a0 a1 a2 a3
  have hx := x.isLt
  have hy := y.isLt
  apply BitVec.eq_of_toNat_eq
  omega

/-- UNTESTED. Word 2+k of the second leaf query is limb k of the first answer. -/
theorem wireLeaf2_limb (l tree lf : Nat) (x : BitVec 256) {k : Nat} (hk : k < 4) :
    unpackWord (wireLeaf2 l tree lf x).2 (2 + k) = x.extractLsb' (64 * k) 64 :=
  wireRep_limb KIND_WOTS_LEAF l tree lf 0 0 x hk

/-- UNTESTED. Equal second leaf queries at one address carry equal first answers. -/
theorem wireLeaf2_answer_eq (l tree lf : Nat) {x y : BitVec 256}
    (h : wireLeaf2 l tree lf x = wireLeaf2 l tree lf y) : x = y :=
  wireRep_arg_eq KIND_WOTS_LEAF l tree lf 0 0 h

#print axioms wireRep_limb
#print axioms wireRep_arg_eq
#print axioms wireLeaf2_limb
#print axioms wireLeaf2_answer_eq
end Alias29.Images.FieldTree
