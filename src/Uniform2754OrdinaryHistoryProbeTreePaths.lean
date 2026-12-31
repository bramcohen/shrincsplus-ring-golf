import Uniform2754OrdinaryHistoryProbeTreeAggregate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Tree
def all : ℕ → Finset Leaves
 | 0 => {.leaf false,.leaf true}
 | n+1 => ((all n) ×ˢ (all n)).image pair
def branch (b : Bool) : List Bool ↪ List Bool where
 toFun := List.cons b
 inj' := by intro x y h; exact (List.cons.inj h).2
@[simp] theorem branchApply (b : Bool) (xs : List Bool) : branch b xs = b::xs := rfl
def extend (X Y : Finset (List Bool)) := X.map (branch false) ∪ Y.map (branch true)
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
