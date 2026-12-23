import Uniform2754PackHdrLeafKind
import Uniform2754PackHdrWord1

/-! UNTESTED. The two calls of a doubled WOTS leaf, the circuit query and the replay query, are at the same address
exactly when the replay header is the circuit header with the kind raised from 1 to 9 (2048 more in the low 40 bits)
and word 1 carries the same tree, for any steps and legal fields. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Same layer, leaf, step and tree for the two leaf calls iff the replay header is the circuit header
plus the kind step 2048 in the low 40 bits and the tree words agree. -/
theorem leaf_pair_same_address (hb : 1 ≤ 1) (l l2 w w2 lf lf2 st st2 : Nat) (es : List Node)
    (x : BitVec 256) (hl : l < 16) (hl2 : l2 < 16) (hlf : lf < 4096) (hlf2 : lf2 < 4096)
    (hst : st < 128) (hst2 : st2 < 128) (hw : w < 2 ^ 64) (hw2 : w2 < 2 ^ 64) :
    ((unpackWord (wireRep KIND_WOTS_LEAF l2 w2 lf2 0 st2 x).2 0).toNat % 2 ^ 40 =
        (unpackWord (wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es).2 0).toNat % 2 ^ 40 + 2048 ∧
      (unpackWord (wireRep KIND_WOTS_LEAF l2 w2 lf2 0 st2 x).2 1).toNat =
        (unpackWord (wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es).2 1).toNat) ↔
      (l = l2 ∧ lf = lf2 ∧ st = st2 ∧ w = w2) := by
  rw [wireRep_word0, wireCircuit_word0, packHdr0_low40, packHdr0_low40,
    wireRep_word1 _ _ _ _ _ _ _ hw2, wireCircuit_word1 _ _ _ _ _ _ _ _ _ hw]
  simp only [KIND_WOTS_LEAF, KIND_REP, TAG_CIRCUIT]
  constructor
  · rintro ⟨a, b⟩
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    omega

#print axioms leaf_pair_same_address
end Alias29.Images.FieldTree
