import Top2752Retained

/-! Statement and proofs; built by the lead before landing.

Appending a leaf to the leaf list keeps every earlier triple. -/
namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false

theorem triples_append_prefix (pre : List Leaf) (lf : Leaf) {i : Nat} (hi : i < pre.length) :
    (triples (pre ++ [lf])).getD i default = (triples pre).getD i default := by
  unfold triples
  rw [List.map_append, List.getD_append _ _ _ _ (by simpa using hi)]

#print axioms triples_append_prefix
end Alias29.U2752.Top
