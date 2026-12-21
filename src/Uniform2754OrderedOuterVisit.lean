import Uniform2754OrderedOuterOverlap
import Uniform2754OrderedPartialExpansion
import Alias29PinWord
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Outer
open Reentry.Partial
variable {I : Type} [DecidableEq I] {P : I → Path} {p : Fin 44} {g t : ℕ}

theorem visitAfter {a w : Path} {i h : ℕ} {y : ℤ}
    (first : markAt a w i g y) (u : g ≤ 8)
    (visit : a.site (i+1+h+1) = Sibling w (i+1+h)) : g < h+1 := by
  by_contra bad
  obtain ⟨s,l,r,b⟩ := nextSibling w i h
  rw [←visit,show i+1+h+1=i+1+(h+1) by omega] at b
  have c := Reentry.Partial.fromPath (a:=a) (i:=i+1) b first.2.2 (by omega)
  have z := centeredBefore c l r
  rw [Nat.add_sub_of_le (by omega : h+1 ≤ g)] at z
  have small := size_mono u
  change size g ≤ 256 at small
  exact centerNotMarker z (by omega) ⟨y,first.1,first.2.1,rfl⟩

theorem visitedCopy (i : I) (z : Ticket × Ticket) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (first : P i = Event.path k z.1) (lo : p.val < t) (hi : t < 44)
    (v : Visited (paths P) (t+1) (Sibling (Event.path k x) t)) :
    Visited (paths (splitPair P i (afterPair k x p g z))) (t+1) (Sibling (Event.path k x) t) := by
  obtain ⟨a,e⟩ := v
  change (P a).site (t+1) = _ at e
  by_cases eq : a=i
  · subst a
    rw [first] at e
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show p.val+1 ≤ t by omega)
    have m : markAt (Event.path k z.1) (Event.path k x) p.val g (size g) :=
      ⟨by have := size_pos g;omega,le_rfl,start⟩
    have lt := visitAfter m u e
    refine ⟨reroute i (outwardBit k x p g z.1) (some i),?_⟩
    change (splitPair P i _ _).site _ = _
    rw [readSelf,selectedBranch,linked z start (by omega) (by omega)]
    exact e
  refine ⟨some a,?_⟩
  change (splitPair P i _ _).site _ = _
  simpa only [splitPair,if_neg eq] using e
#print axioms visitedCopy
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
