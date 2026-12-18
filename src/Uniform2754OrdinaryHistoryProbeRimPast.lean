import Uniform2754OrdinaryHistoryProbeRimService
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {J : Type} (ranks : Ranks J) {u : ↥(entire w)}

def past (S R : Finset Probe) (t : ℕ) :=
  ∀ q ∈ R,q ∈ S ∧ required q ∧ ∃ k ys,k<t ∧ q=Probe.later k ys

theorem pastAdd (h : past S R t) (lo : 36 ≤ t) (hi : t<44)
    (hx : X ∈ Seam.Tree.all (45-t)) (ok : Seam.Tree.family t (Seam.Tree.paths X) ⊆ S) :
    past S (R ∪ Seam.Tree.family t (Seam.Tree.paths X)) (t+1) := by
  intro q hq
  rcases mem_union.mp hq with g|g
  · obtain ⟨a,b,k,z,u,v⟩ := h q g
    exact ⟨a,b,k,z,by omega,v⟩
  refine ⟨ok g,?_⟩
  obtain ⟨ys,hy,rfl⟩ := mem_image.mp g
  exact ⟨⟨lo,hi,(memWords _ _).mp (Seam.Tree.selected hx hy)⟩,t,ys,by omega,rfl⟩

theorem earlier (h : past S R t) (time : t ≤ 36+u.val.1.val)
    (z : Pattern u.val) (j : J) :
    (∃ q ∈ R,q ∈ recorded w ranks S (some ⟨u,z⟩,j)) ↔
    stopped R w (36+u.val.1.val) u.val.2 := by
  obtain ⟨a,l,f⟩ := reportExist u z
  have k (i : ℕ) (ys : List Bool) (e : Probe.later i ys ∈ R) :
      Probe.later i ys ∈ recorded w ranks S (some ⟨u,z⟩,j) ↔
        trace ys (i+1) (Sibling w i) (36+u.val.1.val)=u.val.2 := by
    obtain ⟨need,⟨lo,hi,len⟩,d,b,g,m⟩ := h _ e
    have lt : i<t := (Probe.later.inj m).1.symm ▸ g
    rw [←f,exactRecord l need,beforeOrAfter f lo hi len]
    simp [show ¬36+u.val.1.val ≤ i by omega,show i<36+u.val.1.val by omega,eq_comm]
  constructor
  · rintro ⟨q,e,g⟩
    obtain ⟨_,_,d,b,l',rfl⟩ := h q e
    exact ⟨d,b,e,by omega,(k d b e).mp g⟩
  rintro ⟨d,b,e,_,g⟩
  exact ⟨_,e,(k d b e).mpr g⟩
#print axioms earlier
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
