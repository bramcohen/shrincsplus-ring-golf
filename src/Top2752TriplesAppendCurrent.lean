import Top2752Retained

/-! Statement and proofs; built by the lead before landing.

Appending a leaf to the leaf list puts its triple at the old length. -/
namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false

theorem triples_append_current (pre : List Leaf) (lf : Leaf) :
    (triples (pre ++ [lf])).getD pre.length default = triple lf := by
  unfold triples
  rw [List.map_append, List.getD_append_right _ _ _ _ (by simp)]
  simp

#print axioms triples_append_current
end Alias29.U2752.Top
