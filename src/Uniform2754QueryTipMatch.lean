import Uniform2754QueryNodeAt

/-! UNTESTED. Searching a WOTS leaf circuit query for a node, only over the positions of its actual node list (at
most three), finds the node exactly when it is one of the tips, for any step (nonce). Padding positions are never
searched. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Boolean search for `y` over the first `n` node positions of a query. -/
def anyNodeAt (q : Query) (n : Nat) (y : Node) : Bool := (List.range n).any fun i => nodeAt q i y

/-- UNTESTED. Over the actual tips of a one-block WOTS leaf circuit query, the search succeeds iff `y` is a tip. -/
theorem anyNodeAt_leaf (hb : 1 ≤ 1) (l w lf st : Nat) (es : List Node) (hlen : es.length ≤ 3) (y : Node) :
    anyNodeAt (wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es) es.length y = true ↔ y ∈ es := by
  rw [anyNodeAt, List.any_eq_true, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, e⟩
    have hi' := List.mem_range.1 hi
    exact ⟨i, hi', (nodeAt_wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es (by omega) hi' (by omega) y).1 e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨i, List.mem_range.2 hi,
      (nodeAt_wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es (by omega) hi (by omega) y).2 e⟩

#print axioms anyNodeAt_leaf
end Alias29.Images.FieldTree
