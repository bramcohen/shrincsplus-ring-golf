import Alias29TreeDouble

/-! UNTESTED. The second leaf query `wireLeaf2` carries the first answer in words 2 to 5, four 64-bit limbs; reading
them back recovers the answer, so two second queries at one address are equal only for equal first answers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Word 2+k of the second leaf query is limb k of the first answer, for k below 4. -/
theorem wireLeaf2_limb (l tree lf : Nat) (x : BitVec 256) {k : Nat} (hk : k < 4) :
    unpackWord (wireLeaf2 l tree lf x).2 (2 + k) = x.extractLsb' (64 * k) 64 := by
  unfold wireLeaf2 wireRep
  rw [query_word 1 (by decide) _ (by omega)]
  interval_cases k <;> simp

/-- UNTESTED. Equal second leaf queries at one address carry equal first answers. -/
theorem wireLeaf2_answer_eq (l tree lf : Nat) {x y : BitVec 256}
    (h : wireLeaf2 l tree lf x = wireLeaf2 l tree lf y) : x = y := by
  have e (k : Nat) (hk : k < 4) : x.extractLsb' (64 * k) 64 = y.extractLsb' (64 * k) 64 := by
    rw [← wireLeaf2_limb l tree lf x hk, ← wireLeaf2_limb l tree lf y hk, h]
  have a0 := congrArg BitVec.toNat (e 0 (by omega))
  have a1 := congrArg BitVec.toNat (e 1 (by omega))
  have a2 := congrArg BitVec.toNat (e 2 (by omega))
  have a3 := congrArg BitVec.toNat (e 3 (by omega))
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at a0 a1 a2 a3
  have hx := x.isLt
  have hy := y.isLt
  apply BitVec.eq_of_toNat_eq
  omega

#print axioms wireLeaf2_limb
#print axioms wireLeaf2_answer_eq
end Alias29.Images.FieldTree
