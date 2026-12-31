import Uniform2754OrdinaryHistoryProbeTreeAll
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
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
