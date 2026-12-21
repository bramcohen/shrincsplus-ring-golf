import Uniform2754OrderedOuterVisit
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

open PartialWord
theorem directCopy (i : I) (z : Ticket × Ticket) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (first : P i = Event.path k z.1) (lo : p.val < t) (hi : t < 44)
    (pre : p.val+1+g < 44) (q : Ranks I)
    (h : Paired.covered (Event.path k x) P q t) :
    Paired.covered (Event.path k x) (splitPair P i (afterPair k x p g z)) (duplicate i q) t := by
  rcases h with a|⟨a,send,rank⟩
  · exact Or.inl (visitedCopy i z u start first lo hi a)
  let old := if t=p.val+1+g then false else outwardBit k x p g z.1
  refine Or.inr ⟨reroute i old (some a),?_,?_⟩
  · change nextSite (P a) t = _ at send
    change nextSite (splitPair P i _ _) t = _
    by_cases same : a=i
    · subst a
      rw [first] at send
      have inside := inCone (k:=k) (x:=x) lo
      rw [←send] at inside
      obtain ⟨_,e⟩ := pairSend z u pre start lo (by omega) inside
      rw [readSelf]
      exact e.symm.trans send
    rw [readOther same]
    exact send
  have digit : stripDigits (duplicate i q).1 (reroute i old (some a)) t = stripDigits q.1 a t := by
    simp only [stripDigits,Paths.ordinary,dif_pos (show t/4 < 11 by omega),duplicateAt]
  rw [digit]
  exact rank
#print axioms directCopy
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
