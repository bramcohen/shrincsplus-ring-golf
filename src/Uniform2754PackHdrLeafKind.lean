import Uniform2754PackHdrWire

/-! UNTESTED. The kind field (bits 8 to 11) of header word 0 tells the two leaf calls apart: the circuit query of a
WOTS leaf has kind 1 and its replay query has kind 9, so their header words always differ. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Bits 8 to 11 of the packed header word are the kind modulo 16. -/
theorem packHdr0_kind_field (tag kind layer idx1 idx2 step hiMask : Nat) :
    ((packHdr0 tag kind layer idx1 idx2 step hiMask).toNat >>> 8) % 16 = kind % 16 := by
  unfold packHdr0
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- UNTESTED. Word 0 of a replay query is the packed replay header with an empty mask. -/
theorem wireRep_word0 (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) :
    unpackWord (wireRep kind layer word1 idx1 idx2 j x).2 0 =
      packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 j 0 := by
  unfold wireRep
  rw [query_word 1 (by decide) _ (by omega)]
  simp

/-- UNTESTED. The header word of a WOTS leaf circuit query never equals the header word of a WOTS leaf replay
query, for any layers, tree words, leaves, steps, tips and answers. -/
theorem leaf_first_ne_second (hb : 1 ≤ 1) (l l2 w w2 lf lf2 st st2 : Nat) (es : List Node)
    (x : BitVec 256) :
    unpackWord (wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es).2 0 ≠
      unpackWord (wireRep KIND_WOTS_LEAF l2 w2 lf2 0 st2 x).2 0 := by
  intro e
  have k := congrArg (fun b : BitVec 64 => (b.toNat >>> 8) % 16) e
  simp only at k
  rw [wireCircuit_word0, wireRep_word0, packHdr0_kind_field, packHdr0_kind_field] at k
  simp only [KIND_WOTS_LEAF, KIND_REP] at k
  omega

#print axioms packHdr0_kind_field
#print axioms wireRep_word0
#print axioms leaf_first_ne_second
end Alias29.Images.FieldTree
