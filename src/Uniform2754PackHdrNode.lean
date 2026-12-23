import Uniform2754PackHdrPayload
import Uniform2754PackHdrMaskBit
import Alias29SrTopTree

/-! UNTESTED. A circuit query holds node `i` in its decoded wire entry exactly when both low limbs and the top bit
match the nominated node. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. For at most 24 nodes, an in-range node `i` and room for its two payload words, node `i` equals a
nominated node `y` iff the decoded low limbs and the decoded top bit all match `y`. -/
theorem wireCircuit_node_iff (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) (hlen : nodes.length ≤ 24) {i : Nat} (hi : i < nodes.length)
    (hcap : 3 + 2 * i < 8 * blocks) (y : Node) :
    nodes[i] = y ↔
      (unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 (2 + 2 * i) = nodeLo0 y ∧
        unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 (3 + 2 * i) = nodeLo1 y ∧
        (((unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 0).toNat >>> 40) /
          2 ^ i) % 2 = nodeHiBit y) := by
  rw [wireCircuit_payload_lo0 blocks hb kind layer word1 idx1 idx2 step nodes hi hcap,
    wireCircuit_payload_lo1 blocks hb kind layer word1 idx1 idx2 step nodes hi hcap,
    wireCircuit_hiBit blocks hb kind layer word1 idx1 idx2 step nodes hlen hi]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨a, b, c⟩
    exact Sr.node_eq_of_parts a b c

#print axioms wireCircuit_node_iff
end Alias29.Images.FieldTree
