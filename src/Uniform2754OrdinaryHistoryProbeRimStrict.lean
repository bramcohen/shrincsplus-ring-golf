import Uniform2754OrdinaryHistoryProbeRimSets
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

variable {u : StampKey w}

theorem strict (lo : 36 ≤ t) :
    u ∈ Seam.Tree.sitesOf w lo ↔ t < stamp u ∧
    ∃ j,0 < j ∧ j < 2^(stamp u-(t+1)) ∧ pt u=mark (Sibling w t) (stamp u-(t+1)) j := by
  constructor
  · intro g
    obtain ⟨e,_,rfl⟩ := mem_image.mp g
    have k : stamp (Seam.Tree.position w lo e) = t+1+layer e.val := by
      simp only [stamp,Seam.Tree.position];omega
    have q := indexBound e.val
    rw [k,Nat.add_sub_cancel_left]
    exact ⟨by omega,Seam.Tree.index e.val,q.1,q.2,rfl⟩
  rintro ⟨g,i,h,k,p⟩
  obtain ⟨e,l,rfl⟩ := makeIndex _ _ h k
  refine Seam.Tree.interior lo e ?_ ?_
  · change stamp u=t+1+layer e
    omega
  rw [←l] at p
  exact p

theorem disjointOut (lo : 36 ≤ t) : Disjoint (Seam.Tree.sitesOf w lo) (exitAt w t) := by
  rw [disjoint_left]
  intro u g b
  obtain ⟨q,i,l,h,p⟩ := (strict lo).mp g
  obtain ⟨_,z⟩ := leavesMark.mp b
  have k := stampLimit u
  have e := distinct (by omega) h.le (smallOffset _ _) (p.symm.trans z)
  cases a : w.dir t <;> simp [a,offset] at e <;> omega

theorem childSide (lo : 36 ≤ t) (g : u ∈ Seam.Tree.sitesOf w lo ∪ exitAt w t) :
    t < stamp u ∧ ∃ j,j ≤ 2^(stamp u-(t+1)) ∧
       j ≠ offset (stamp u-(t+1)) (w.dir t) ∧
       pt u=mark (Sibling w t) (stamp u-(t+1)) j := by
  rcases mem_union.mp g with h|h
  · obtain ⟨q,i,l,k,p⟩ := (strict lo).mp h
    exact ⟨q,i,k.le,by cases w.dir t <;> simp [offset] <;> omega,p⟩
  obtain ⟨q,p⟩ := leavesMark.mp h
  exact ⟨q,_,smallOffset _ (!(w.dir t)),by cases w.dir t <;> simp [offset];exact Ne.symm (by positivity),p⟩
#print axioms childSide
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
