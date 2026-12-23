import Uniform2754PackHdrNode

/-! UNTESTED. One Boolean node match on a query: node `i` is `y` when words 2+2i and 3+2i are the low limbs of `y`
and bit 40+i of word 0 is its top bit. On a circuit query it is exactly equality with node `i`. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Boolean read of node `i` of a query against a nominated node. -/
def nodeAt (q : Query) (i : Nat) (y : Node) : Bool :=
  unpackWord q.2 (2 + 2 * i) == nodeLo0 y && unpackWord q.2 (3 + 2 * i) == nodeLo1 y &&
    (((unpackWord q.2 0).toNat >>> 40) / 2 ^ i) % 2 == nodeHiBit y

/-- UNTESTED. On a circuit query of at most 24 nodes with room for node `i`, the Boolean read is equality with
node `i`. -/
theorem nodeAt_wireCircuit (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) (hlen : nodes.length ≤ 24) {i : Nat} (hi : i < nodes.length)
    (hcap : 3 + 2 * i < 8 * blocks) (y : Node) :
    nodeAt (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes) i y = true ↔ nodes[i] = y := by
  rw [wireCircuit_node_iff blocks hb kind layer word1 idx1 idx2 step nodes hlen hi hcap y]
  simp only [nodeAt, Bool.and_eq_true, beq_iff_eq, and_assoc]

#print axioms nodeAt_wireCircuit
end Alias29.Images.FieldTree
