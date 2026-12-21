import Uniform2754OrderedOuterFund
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

open Contacts.Wave
variable {q cert J : ℕ}
theorem preserved (i : I) (z : Ticket × Ticket) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (first : P i = Event.path k z.1) (lo : p.val < t) (lim : t-p.val+J ≤ 8)
    (absent : ¬Visited (paths (splitPair P i (afterPair k x p g z))) (t+1)
      (Sibling (Event.path k x) t))
    (h : funded t J q cert (Event.path k x) P) :
    funded t J q cert (Event.path k x) (splitPair P i (afterPair k x p g z)) := by
  obtain ⟨S,W,paid,marks⟩ := h
  have skip : i ∉ S := by
    intro hin
    obtain ⟨_,r,hr,y,m,small,_⟩ := marks i hin
    exact absent (sharedVisit i z u start first lo m small (by omega))
  refine ⟨S.image some,fun a => a.elim 0 W,?_,?_⟩
  · rw [sum_image (fun _ _ _ _ h => Option.some.inj h)]
    exact paid
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have ne : b ≠ i := by rintro rfl; exact skip hb
  simp only [splitPair,if_neg ne]
  exact marks b hb
#print axioms preserved
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
