import Uniform2754PackHdrWire
import Uniform2754PackHdrMask24

/-! UNTESTED. The top bit of node `i` is read from the upper 24 bits of word 0 of the circuit query. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. For at most 24 nodes and an in-range position `i`, bit `i` of the upper mask in word 0 of the
circuit query is the top bit of node `i`. -/
theorem wireCircuit_hiBit (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) (hlen : nodes.length ≤ 24) {i : Nat} (hi : i < nodes.length) :
    (((unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 0).toNat >>> 40) /
      2 ^ i) % 2 = nodeHiBit nodes[i] := by
  rw [wireCircuit_word0, packHdr0_mask_recovered _ _ _ _ _ _ nodes hlen]
  exact hiMaskOf_bit nodes hi

#print axioms wireCircuit_hiBit
end Alias29.Images.FieldTree
