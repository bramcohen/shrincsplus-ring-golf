import Alias29ColumnFamilyWire
import Uniform2754QuerySite
import Uniform2754QueryNodeAt

/-! UNTESTED. For a legal family location, the masked site of its query is the tag without the two child flags
(kind, layer, index, height, count), and the node reader at positions 0 and 1 tests the left and right child. -/
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Location

/-- UNTESTED. The masked site of a legal location is the low five fields of its tag. -/
theorem querySite_eq {x : Location} (h : x.ok) :
    querySite x.query = x.kind * 256 + x.l * 4096 + x.idx * 2 ^ 16 + x.height * 2 ^ 28 + x.n * 2 ^ 33 := by
  have a := x.a.isLt
  have b := x.b.isLt
  unfold querySite
  rw [header h, tag]
  unfold ok at h
  omega

/-- UNTESTED. Position 0 of the reader tests the left child. -/
theorem nodeAt_left (x : Location) (y : Node) : nodeAt x.query 0 y = true ↔ x.a = y :=
  nodeAt_wireCircuit 1 (by decide) x.kind x.l x.tree x.idx x.height x.n [x.a, x.b] (by simp) (by simp)
    (by decide) y

/-- UNTESTED. Position 1 of the reader tests the right child. -/
theorem nodeAt_right (x : Location) (y : Node) : nodeAt x.query 1 y = true ↔ x.b = y :=
  nodeAt_wireCircuit 1 (by decide) x.kind x.l x.tree x.idx x.height x.n [x.a, x.b] (by simp) (by simp)
    (by decide) y

#print axioms querySite_eq
#print axioms nodeAt_left
#print axioms nodeAt_right
end Location
end
end Alias29.Shortage.Keys.Family
