import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired
namespace Auxiliary
variable {p : Fin 44} {s : ℕ}

/-- Both paths can supply unranked children. For a send, read the
original owner's digit on the carrier at the common child, and on
the selected continuation afterwards. -/
def routed (k : Fin 3) (p : Fin 44) (s : ℕ) (x : Ticket)
    (i : Fin n) (a : Bucket n) (z : Ticket × Ticket) :=
  let Q := splitPair (Event.path k ∘ a) i (afterPair k x p s z)
  ∀ t, p.val < t → t < 44 →
    Joined (paths Q) (45-t) (t+1) (Sibling (Event.path k x) t) ∨
    ∃ r : Fin n,
      nextSite (Q (reroute i (if t=p.val+1+s then false else outwardBit k x p s z.1)
        (some r))) t = Sibling (Event.path k x) t ∧
      Event.digits x t ≤ Event.digits (a r) t

theorem routeValid (i : Fin n) (a : Bucket n) (w : Ticket) (u : s ≤ 8)
    (pre : p.val+1+s < 44)
    (start : (firstFrame k x p.val).atSite s
      ((Event.path k (a i)).site (p.val+1+s)) (1024+size s))
    (ok : Reentry.Uniform2754.HighSource.suffix k n x p.val a) :
    routed k p s x i a (a i,w) := by
  let z := (a i,w)
  let P := Event.path k ∘ a
  let Q := splitPair P i (afterPair k x p s z)
  let go := fun t => reroute i (if t=p.val+1+s then false else outwardBit k x p s z.1)
  have hit (r : Fin n) (t : ℕ) (lo : p.val < t) (hi : t < 46)
      (inner : inside (firstFrame k x p.val) (t-p.val) (nextSite (P r) t)) :
      nextSite (P r) t = nextSite (Q (go t (some r))) t := by
    unfold Q go
    by_cases e : r = i
    · subst r
      rw [readSelf]
      exact (pairSend z u pre start lo hi inner).2
    rw [readOther e]
  have sim : Sim (firstFrame k x p.val) p P Q := by
    constructor
    · intro r
      refine ⟨reroute i (outwardBit k x p s z.1) (some r),?_⟩
      unfold Q
      by_cases e : r = i
      · subst r
        rw [readSelf,selectedBranch,linked z start (by omega : p.val+1+s < 46) le_rfl]
        rfl
      rw [readOther e]
    exact fun r t lo hi h => ⟨_,hit r t lo hi h⟩
  intro t lo hi
  rcases ok.1 t lo hi with joined | ⟨r,b,digit⟩
  · left
    exact sim.transfer (by omega : p.val < t+1) (by omega : 45-t+(t+1)=46)
      (show inside (firstFrame k x p.val) (t+1-(p.val+1)) (Sibling (Event.path k x) t) by
        rw [Nat.add_sub_add_right];exact inCone lo) joined
  change nextSite (P r) t = Sibling (Event.path k x) t at b
  have inside := inCone (k:=k) (x:=x) lo
  rw [←b] at inside
  exact Or.inr ⟨r,(hit r t lo (by omega) inside).symm.trans b,digit⟩

#print axioms routeValid
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
