import Uniform2754PackHdrSite40
import Alias29TreeDouble

/-! UNTESTED. Word 0 of `wireCircuit` is `packHdr0` with the mask of the node top bits, so its low 40 bits do not
depend on the nodes. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Word 0 of a circuit query is the packed header word. -/
theorem wireCircuit_word0 (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) :
    unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 0 =
      packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf nodes) := by
  unfold wireCircuit
  rw [query_word blocks hb _ (by omega)]
  simp

/-- UNTESTED. The low 40 bits of word 0 of a circuit query do not depend on its nodes. -/
theorem wireCircuit_site40 (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes nodes2 : List Node) :
    (unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 0).toNat % 2 ^ 40 =
      (unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes2).2 0).toNat % 2 ^ 40 := by
  rw [wireCircuit_word0, wireCircuit_word0]
  exact packHdr0_low40_mask _ _ _ _ _ _ _ _

#print axioms wireCircuit_word0
#print axioms wireCircuit_site40
end Alias29.Images.FieldTree
