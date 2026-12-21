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

theorem sharedVisit (i : I) (z : Ticket × Ticket) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (first : P i = Event.path k z.1) (lo : p.val < t)
    {r : ℕ} {y : ℤ} (second : markAt (P i) (Event.path k x) t r y)
    (small : y < size r) (early : t-p.val+r ≤ 8) :
    Visited (paths (splitPair P i (afterPair k x p g z))) (t+1) (Sibling (Event.path k x) t) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show p.val+1 ≤ t by omega)
  have m : markAt (P i) (Event.path k x) p.val g (size g) := by
    rw [first]
    exact ⟨by have := size_pos g;omega,le_rfl,start⟩
  obtain ⟨eq,_,hit⟩ := overlapEdge m u second small (by omega)
  let v := (twins (p.val+1+g) ((firstFrame k x p.val).turnBit false) z).1
  have walkAt : (firstFrame k x p.val).atSite (h+1)
      ((carry k x p g v).site (p.val+1+(h+1))) (size (h+1)) := by
    simpa only [Bool.toNat_false,Nat.cast_zero,sub_zero,carry] using
      walking (j:=p.val) (g:=g) (k:=k) (x:=x) (Event.path k v) false
        (!((firstFrame k x p.val).turnBit (Event.turn v (p.val+1+g)))) (by omega : h+1 ≤ g)
  refine ⟨none,?_⟩
  change (carry k x p g v).site (p.val+1+h+1) = _
  rw [show p.val+1+h+1=p.val+1+(h+1) by omega]
  exact samePoint walkAt hit
#print axioms sharedVisit
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
