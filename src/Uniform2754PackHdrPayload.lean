import Uniform2754PackHdrWire

/-! UNTESTED. Payload words 2+2*i and 3+2*i of a circuit query are the two low limbs of node `i`, when the query
has room for them. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Word 2+2*i of a circuit query is the first low limb of node `i`. -/
theorem wireCircuit_payload_lo0 (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) {i : Nat} (hi : i < nodes.length) (hcap : 3 + 2 * i < 8 * blocks) :
    unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 (2 + 2 * i) =
      nodeLo0 nodes[i] := by
  have h0 : ¬ (2 + 2 * i = 0) := by omega
  have h1 : ¬ (2 + 2 * i = 1) := by omega
  unfold wireCircuit
  rw [query_word blocks hb _ (by omega)]
  simp only [if_neg h0, if_neg h1]
  unfold nodesPayloadWord
  have e1 : 2 + 2 * i - 2 = 2 * i := by omega
  have e2 : 2 * i / 2 = i := by omega
  have e3 : 2 * i % 2 = 0 := by omega
  rw [e1, e2, e3, List.getElem?_eq_getElem hi]
  simp

/-- UNTESTED. Word 3+2*i of a circuit query is the second low limb of node `i`. -/
theorem wireCircuit_payload_lo1 (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) {i : Nat} (hi : i < nodes.length) (hcap : 3 + 2 * i < 8 * blocks) :
    unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 (3 + 2 * i) =
      nodeLo1 nodes[i] := by
  have h0 : ¬ (3 + 2 * i = 0) := by omega
  have h1 : ¬ (3 + 2 * i = 1) := by omega
  unfold wireCircuit
  rw [query_word blocks hb _ (by omega)]
  simp only [if_neg h0, if_neg h1]
  unfold nodesPayloadWord
  have e1 : 3 + 2 * i - 2 = 2 * i + 1 := by omega
  have e2 : (2 * i + 1) / 2 = i := by omega
  have e3 : (2 * i + 1) % 2 = 1 := by omega
  rw [e1, e2, e3, List.getElem?_eq_getElem hi]
  simp

#print axioms wireCircuit_payload_lo0
#print axioms wireCircuit_payload_lo1
end Alias29.Images.FieldTree
