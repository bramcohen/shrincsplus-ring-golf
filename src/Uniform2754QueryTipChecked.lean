import Uniform2754QueryCheckedNode

/-! UNTESTED. The bounded tip reader over the three slots of a one-block WOTS leaf circuit query, each slot read with
the checked reader at the declared count: it finds `y` exactly when `y` is a tip, and a slot past the count is
rejected for every node, the zero node included, so padding never matches. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Checked search over the three tip slots with declared count `n`. -/
def tipSearch (q : Query) (n : Nat) (y : Node) : Bool := (List.range 3).any fun i => checkedNodeAt q 1 n i y

/-- UNTESTED. A slot past the declared count is rejected for every node. -/
theorem tipSlot_pad (q : Query) {n i : Nat} (h : n ≤ i) (y : Node) : checkedNodeAt q 1 n i y = false :=
  checkedNodeAt_out q (by omega) y

/-- UNTESTED. On a WOTS leaf circuit query with at most three tips and any step, the search succeeds iff `y` is a
tip. -/
theorem tipSearch_leaf (hb : 1 ≤ 1) (l w lf st : Nat) (es : List Node) (hlen : es.length ≤ 3) (y : Node) :
    tipSearch (wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es) es.length y = true ↔ y ∈ es := by
  rw [tipSearch, List.any_eq_true, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, _, e⟩
    obtain ⟨hi, _, e⟩ := (checkedNodeAt_wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es (by omega) i y).1 e
    exact ⟨i, hi, e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨i, List.mem_range.2 (by omega),
      (checkedNodeAt_wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es (by omega) i y).2 ⟨hi, by omega, e⟩⟩

#print axioms tipSlot_pad
#print axioms tipSearch_leaf
end Alias29.Images.FieldTree
