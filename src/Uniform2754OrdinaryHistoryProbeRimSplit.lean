import Uniform2754OrdinaryHistoryProbeRimStrict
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

theorem divide (lo : 36 ≤ t) (future : t < stamp u) :
    u ∈ activeAt w t ↔ u ∈ activeAt w (t+1) ∪ (Seam.Tree.sitesOf w lo ∪ exitAt w t) := by
  let d := stamp u-(t+1)
  have k := stampLimit u
  have h : d+1 ≤ 9 := by dsimp [d];omega
  have m : stamp u-t=d+1 := by dsimp [d];omega
  constructor
  · intro hu
    obtain ⟨_,i,l,e⟩ := liveMark.mp hu
    rw [m] at l e
    obtain ⟨b,j,g,p⟩ := splitMark (w.site t) l
    rw [p] at e
    by_cases hb : b=w.dir t
    · subst b
      exact mem_union_left _ (liveMark.mpr ⟨by omega,j,g,by rw [w.follows];exact e⟩)
    have he : b=(!(w.dir t)) := by cases b <;> cases hb' : w.dir t <;> simp [hb'] at hb ⊢
    subst b
    by_cases q : j=offset d (w.dir t)
    · subst j
      have a := (crossing _ h (w.site t) (w.dir t) _ _
          (smallOffset _ (!(w.dir t))) g).mpr ⟨rfl,rfl⟩
      exact mem_union_left _ (liveMark.mpr ⟨by omega,_,smallOffset _ (!(w.dir t)),
        by rw [w.follows];exact e.trans a.symm⟩)
    apply mem_union_right
    by_cases z : j=offset d (!(w.dir t))
    · subst j
      exact mem_union_right _ (leavesMark.mpr ⟨future,e⟩)
    apply mem_union_left
    refine (strict lo).mpr ⟨future,j,?_,?_,e⟩
    all_goals cases a : w.dir t <;> simp [a,offset] at q z <;> dsimp [d] at * <;> omega
  intro hu
  refine liveMark.mpr ⟨future.le,?_⟩
  rcases mem_union.mp hu with u|u
  · exact climb w future (liveMark.mp u).2
  obtain ⟨_,j,l,_,p⟩ := childSide lo u
  rw [insideFrame,m]
  have z := smallOffset d (!(w.dir t))
  refine ⟨offset d (!(w.dir t))+j,by rw [pow_succ];dsimp [d] at *;omega,?_⟩
  rw [←above]
  exact p

theorem disjointNext (lo : 36 ≤ t) :
    Disjoint (activeAt w (t+1)) (Seam.Tree.sitesOf w lo ∪ exitAt w t) := by
  rw [disjoint_left]
  intro u a g
  obtain ⟨h,i,l,e⟩ := liveMark.mp a
  obtain ⟨_,j,k,b,p⟩ := childSide lo g
  rw [w.follows] at e
  have z := stampLimit u
  exact b ((crossing _ (by omega) _ _ _ _ l k).mp (e.symm.trans p)).2
#print axioms divide
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
