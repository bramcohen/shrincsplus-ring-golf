import Uniform2754OrderedPartialRank
import Uniform2754OrderedContinuingCell
import Uniform2754OrderedContinuingSplice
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

namespace PartialWord
open Reentry.Paired.Forest
variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Path} {Q : Option I → Path} {p : Fin 44}
variable {B : ℕ}
theorem avgCopy (i0 : I) (q : Ranks I) (small : p.val < s) (c : Equiv.Perm (Option I))
    (old : Fin 11 → Bool)
    (ends : ∀ i, (P i).site 44 = (Q (c (some i))).site 44)
    (hits : ∀ i t, p.val < t → t < 44 → inside (firstFrame k x p.val) (t-p.val) (nextSite (P i) t) →
      ∃ j, nextSite (P i) t = nextSite (Q j) t)
    (rank : ∀ i t, p.val < t → (u : t < 44) → nextSite (P i) t = Sibling (Event.path k x) t →
      nextSite (Q (reroute i0 (old ⟨t/4,by omega⟩) (some i))) t = Sibling (Event.path k x) t) :
    avg (required s B (Event.path k x) P q) ≤ avg (required s B (Event.path k x) Q (duplicate i0 q)) := by
  let : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  let r := fun b => reroute i0 (old b)
  refine avgPad (rankEquiv r) _ _ ?_
  intro a
  unfold required future
  refine avgPad (columnEquiv c) _ _ ?_
  intro d
  apply avgMono
  intro b
  have cp := transfer (P:=P) (Q:=Q) (k:=k) (x:=x) small d.1 (columnEquiv c d)
    (fun i => ⟨c (some i),ends i,by simp [columnEquiv]⟩)
    hits (Paired.Forest.clamp B q a.1) (Paired.Forest.clamp B (duplicate i0 q) (rankEquiv r a)) rfl (fun i t z u e =>
      ⟨_,rank i t z u e,matching i0 i q old a t (by omega)⟩) b
  exact indicMono cp

variable {g : ℕ}
theorem physicalMean (q : Ranks I) (i : I) (z : Ticket × Ticket) (u : g ≤ 8)
    (small : p.val < s) (pre : p.val+1+g < 44)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (first : P i = Event.path k z.1) :
    avg (required s B (Event.path k x) P q) ≤
      avg (required s B (Event.path k x) (splitPair P i (afterPair k x p g z)) (duplicate i q)) := by
  let old := outwardBit k x p g z.1
  let s := p.val+1+g
  refine avgCopy (P:=P) (Q:=splitPair P i (afterPair k x p g z)) (k:=k) (x:=x) i q small (reroute i old)
    (routeWord (Event.path k x) (Event.path k z.1) s old) ?_ ?_ ?_
  · intro j
    by_cases e : j=i
    · subst j
      rw [readSelf,first]
      exact ((congrArg (fun a : Path => a.site 44) (selectedBranch z)).trans
        (linked z start pre (by decide))).symm
    rw [readOther e]
  · intro j t lo hi hit
    by_cases e : j=i
    · subst j
      rw [first] at hit ⊢
      obtain ⟨_,q⟩ := pairSend z u pre start lo (by omega) hit
      exact ⟨reroute i (if t=s then false else old) (some i),by rw [readSelf];exact q⟩
    exact ⟨some j,by simp [splitPair,e]⟩
  intro j t lo hi hit
  by_cases e : j=i
  · subst j
    rw [first] at hit
    rw [readSelf]
    have ih := inCone (k:=k) (x:=x) lo
    rw [← hit] at ih
    obtain ⟨late,q⟩ := pairSend z u pre start lo (by omega) ih
    have sel : routeWord (Event.path k x) (Event.path k z.1) s old ⟨t/4,by omega⟩ =
        (if t=s then false else old) := by
      unfold routeWord
      by_cases same : t=s
      · subst t
        rw [if_pos ⟨rfl,hit⟩,if_pos rfl]
      rw [if_neg same]
      refine if_neg ?_
      rintro ⟨r,h⟩
      change s/4=t/4 at r
      exact sendOnce (notCenterAtSwitch u start) h (by unfold s at *;omega)
        (by unfold s at *;omega) hit
    rw [sel]
    exact q.symm.trans hit
  rw [readOther e];exact hit
#print axioms physicalMean
end PartialWord
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
