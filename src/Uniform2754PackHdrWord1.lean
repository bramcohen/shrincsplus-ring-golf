import Uniform2754PackHdrWire

/-! UNTESTED. Word 1 of both leaf calls, the circuit query and the replay query, is the tree index, read back exactly
when it fits in 64 bits, whatever the step and the payload are. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Word 1 of a circuit query is its `word1` argument when that fits in 64 bits. -/
theorem wireCircuit_word1 (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) (h : word1 < 2 ^ 64) :
    (unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 1).toNat = word1 := by
  have e : unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 1 =
      BitVec.ofNat 64 word1 := by
    unfold wireCircuit
    rw [query_word blocks hb _ (by omega)]
    simp
  rw [e, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- UNTESTED. Word 1 of a replay query is its `word1` argument when that fits in 64 bits. -/
theorem wireRep_word1 (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) (h : word1 < 2 ^ 64) :
    (unpackWord (wireRep kind layer word1 idx1 idx2 j x).2 1).toNat = word1 := by
  have e : unpackWord (wireRep kind layer word1 idx1 idx2 j x).2 1 = BitVec.ofNat 64 word1 := by
    unfold wireRep
    rw [query_word 1 (by decide) _ (by omega)]
    simp
  rw [e, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

#print axioms wireCircuit_word1
#print axioms wireRep_word1
end Alias29.Images.FieldTree
