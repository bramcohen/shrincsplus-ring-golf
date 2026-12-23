import Alias29TreeDouble

/-! UNTESTED. Word 0 of the second leaf query `wireLeaf2` is a header with an empty mask: it does not depend on the
first answer the query carries. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Word 0 of the second leaf query: the replay header of the leaf, with step and mask zero. -/
theorem wireLeaf2_word0 (l tree lf : Nat) (x : BitVec 256) :
    unpackWord (wireLeaf2 l tree lf x).2 0 =
      packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0 := by
  unfold wireLeaf2 wireRep
  rw [query_word 1 (by decide) _ (by omega)]
  simp

/-- UNTESTED. The whole header word of the second leaf query is the same for every first answer. -/
theorem wireLeaf2_word0_answer (l tree lf : Nat) (x y : BitVec 256) :
    unpackWord (wireLeaf2 l tree lf x).2 0 = unpackWord (wireLeaf2 l tree lf y).2 0 := by
  rw [wireLeaf2_word0, wireLeaf2_word0]

#print axioms wireLeaf2_word0
#print axioms wireLeaf2_word0_answer
end Alias29.Images.FieldTree
