import Uniform2754OrdinaryHistoryProbeRimFrame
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

variable {s u : ℕ} {b : Bool}

theorem pairInside (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36 ≤ u) (up : u ≤ 44) (s0 : s ≤ 36+n)
    (p : Pair (a.site u) (step (w.site u) b)) :
    insideFrame w s (36+n) (a.site (36+n)) := by
  have aliasAt : AliasSite (a.site (36+n)) (w.site (36+n)) := by
    by_cases h : a.site u=w.site u
    · have t := centerBefore f k lo up h
      obtain ⟨i,l,q,e⟩ := firstAlias (m:=36+n) (by omega) (by omega)
        (by simpa using f) t (by omega) h
      rw [frontBefore f k l (by omega) e]
      exact e
    have g : AliasSite (a.site u) (w.site u) := by
      rcases p with e|e <;> exact aliasNeeded h e.symm
    rw [frontBefore f k lo up g]
    exact g
  apply ancestor s0 le_rfl
  rw [insideFrame,Nat.sub_self]
  exact atFront aliasAt

theorem guardInside (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (s0 : s ≤ 36+n) (s1 : s ≤ 44) {d : Bool}
    (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) d)) :
    insideFrame w s (36+n) (a.site (36+n)) := by
  by_cases h : step (a.site 44) (a.dir 44)=step (w.site 44) b
  · exact pairInside f k (by decide) le_rfl s0 (h ▸ pairStep _ _)
  have e : a.site 45=incoming (step (w.site 44) b) d := by
    rw [a.follows]
    exact (alternate h p).1
  have f' : frontier w 9 (a.site (36+9)) := by
    refine ⟨step (w.site 44) b,branchStep (t:=44) (by decide)
      (tapeReach w.site w.dir w.follows 36 8),?_⟩
    rw [show 36+9=44+1 by rfl,a.follows]
    exact (alternate h p).2
  have eq := Seam.unique f f' k le_rfl
  subst n
  apply ancestor s1 (by decide)
  rw [insideFrame,show 36+9-44=1 by rfl,e]
  refine ⟨b.toNat+d.toNat,by cases b <;> cases d <;> decide,Fin.ext ?_⟩
  simp only [incoming,step,mark,pow_one]
  omega
#print axioms guardInside
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
