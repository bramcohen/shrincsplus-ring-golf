import Uniform2754OrdinaryHistoryProbeTreeSides
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree

inductive Boundary where
  | joint (d : ℕ)
  | inside (b : Bool) (e : Boundary)
  deriving DecidableEq

def atRoot : ℕ ↪ Boundary := ⟨Boundary.joint,by intro a b h; exact Boundary.joint.inj h⟩
def down (b : Bool) : Boundary ↪ Boundary := ⟨Boundary.inside b,by intro a c h; exact (Boundary.inside.inj h).2⟩

@[simp] theorem rootDef (d : ℕ) : atRoot d = .joint d := rfl
@[simp] theorem downDef (b : Bool) (e : Boundary) : down b e = .inside b e := rfl

def merged (n : ℕ) (X Y : Finset Boundary) :=
  (range n).map atRoot ∪ (X.map (down false) ∪ Y.map (down true))

def banned : Leaves → Finset Boundary
  | .leaf _ => ∅
  | .node x y => merged (overlap (wire x) (wire y)) (banned x) (banned y)

theorem mergedCard (n : ℕ) (X Y : Finset Boundary) :
    (merged n X Y).card = X.card + Y.card + n := by
  have a : Disjoint ((range n).map atRoot) (X.map (down false) ∪ Y.map (down true)) := by
    rw [disjoint_left]
    intro e h
    obtain ⟨d,_,rfl⟩ := mem_map.mp h
    simp
  have b : Disjoint (X.map (down false)) (Y.map (down true)) := by
    rw [disjoint_left]
    intro e h
    obtain ⟨d,_,rfl⟩ := mem_map.mp h
    simp
  rw [merged,card_union_of_disjoint a,card_union_of_disjoint b,card_map,card_map,card_map,
    card_range,add_comm n]

theorem banCount (x : Leaves) : (banned x).card = blocked x := by
  induction x with
  | leaf b => simp [banned,blocked]
  | node x y ix iy => rw [banned,mergedCard,ix,iy,blocked]
#print axioms banCount
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
