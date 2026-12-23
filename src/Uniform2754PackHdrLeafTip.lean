import Uniform2754PackHdrNode

/-! UNTESTED. A one-block WOTS leaf circuit query holds at most three nodes; for such a list the size premises of
`wireCircuit_node_iff` are discharged for every step (nonce), and only the position remains. `wireFoldLeaf` is the
step-zero case. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. In a one-block WOTS leaf circuit query of at most three nodes, with any step, node `i` equals a
nominated node `y` iff the decoded low limbs and the decoded top bit all match `y`. -/
theorem leafCircuit_node_iff (hb : 1 ≤ 1) (l tree lf step : Nat) (es : List Node) (hlen : es.length ≤ 3)
    {i : Nat} (hi : i < es.length) (y : Node) :
    es[i] = y ↔
      (unpackWord (wireCircuit 1 hb KIND_WOTS_LEAF l tree lf 0 step es).2 (2 + 2 * i) = nodeLo0 y ∧
        unpackWord (wireCircuit 1 hb KIND_WOTS_LEAF l tree lf 0 step es).2 (3 + 2 * i) = nodeLo1 y ∧
        (((unpackWord (wireCircuit 1 hb KIND_WOTS_LEAF l tree lf 0 step es).2 0).toNat >>> 40) /
          2 ^ i) % 2 = nodeHiBit y) :=
  wireCircuit_node_iff 1 hb KIND_WOTS_LEAF l tree lf 0 step es (by omega) hi (by omega) y

/-- UNTESTED. The same for `wireFoldLeaf`, the step-zero WOTS leaf query. -/
theorem wireFoldLeaf_node_iff (l tree lf : Nat) (es : List Node) (hlen : es.length ≤ 3) {i : Nat}
    (hi : i < es.length) (y : Node) :
    es[i] = y ↔
      (unpackWord (wireFoldLeaf l tree lf es).2 (2 + 2 * i) = nodeLo0 y ∧
        unpackWord (wireFoldLeaf l tree lf es).2 (3 + 2 * i) = nodeLo1 y ∧
        (((unpackWord (wireFoldLeaf l tree lf es).2 0).toNat >>> 40) / 2 ^ i) % 2 = nodeHiBit y) :=
  leafCircuit_node_iff (by decide) l tree lf 0 es hlen hi y

#print axioms leafCircuit_node_iff
#print axioms wireFoldLeaf_node_iff
end Alias29.Images.FieldTree
