import Uniform2754QueryNodeAt

/-! UNTESTED. A checked node reader: it answers false at positions outside the declared node count, at positions 24
and above (outside the mask), and where words 2+2i, 3+2i fall past the blocks. Inside it agrees with `nodeAt`, and
on a circuit query it is exactly membership at that position. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Node reader guarded by the declared count `n`, the mask width and the payload capacity. -/
def checkedNodeAt (q : Query) (blocks n i : Nat) (y : Node) : Bool :=
  decide (i < n ∧ i < 24 ∧ 3 + 2 * i < 8 * blocks) && nodeAt q i y

/-- UNTESTED. In range the checked reader is the plain reader. -/
theorem checkedNodeAt_in (q : Query) {blocks n i : Nat} (h : i < n ∧ i < 24 ∧ 3 + 2 * i < 8 * blocks)
    (y : Node) : checkedNodeAt q blocks n i y = nodeAt q i y := by
  simp only [checkedNodeAt, decide_eq_true h, Bool.true_and]

/-- UNTESTED. Out of range the checked reader answers false. -/
theorem checkedNodeAt_out (q : Query) {blocks n i : Nat} (h : ¬ (i < n ∧ i < 24 ∧ 3 + 2 * i < 8 * blocks))
    (y : Node) : checkedNodeAt q blocks n i y = false := by
  simp only [checkedNodeAt, decide_eq_false h, Bool.false_and]

/-- UNTESTED. On a circuit query with its own node count, the checked reader succeeds iff the position holds `y`
and the position fits the block. -/
theorem checkedNodeAt_wireCircuit (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) (hlen : nodes.length ≤ 24) (i : Nat) (y : Node) :
    checkedNodeAt (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes) blocks nodes.length i y = true ↔
      ∃ hi : i < nodes.length, 3 + 2 * i < 8 * blocks ∧ nodes[i] = y := by
  by_cases h : i < nodes.length ∧ i < 24 ∧ 3 + 2 * i < 8 * blocks
  · rw [checkedNodeAt_in _ h, nodeAt_wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes hlen h.1 h.2.2 y]
    exact ⟨fun e => ⟨h.1, h.2.2, e⟩, fun ⟨_, _, e⟩ => e⟩
  · rw [checkedNodeAt_out _ h]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hi, hc, _⟩
    exact h ⟨hi, by omega, hc⟩

#print axioms checkedNodeAt_in
#print axioms checkedNodeAt_out
#print axioms checkedNodeAt_wireCircuit
end Alias29.Images.FieldTree
