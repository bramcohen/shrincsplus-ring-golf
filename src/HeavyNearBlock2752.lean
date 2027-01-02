import HeavyNearBit2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (W : Book X) (k : Fin 3) (l : Timeline) (N : Fin 5) (x : Core k)
  (f free : Setting) (B : Finset (Index k l N q))
  (h : ↥B → Reference q k W.layout.first.val l f) (T : Finset (↥B × Orders l f))
  (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

variable (b : X → ℚ) (R : Finset X) (near : Bool)

open Paid.Recovery
open Paid.Carry
open Visits
variable (A : Finset X) {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
  (u : Log.Budget W.allowedEdge b W.edge R A (J.image names))
  (tested : (Fin m → Fin q) → Fin q → Bool)
  (release : ↥T → Fin m → ℕ) (start : ↥T → Fin q → ℕ)
namespace Run
variable (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
variable {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)
  (read : Decodes k W.layout.first.val l N f B h T J names pos)
  (mark : Option (Fin m))
open NearArc Target
variable (a : Pick xs ys) (j : Fin 6) (day : Fin m → ℕ)

def EntryClock :=
  ∀ z i, day (pos.entry z i) = time z (prior ((y z).2 (.inr (.inl i))).1)

theorem empty_lanes (empty : NoForced W k l N f B h T J) (p : ↥T) (hp : p ∈ J)
    (z : Fin 11) (i : Fin (compulsory (f z))) : False := by
  have e := ((h p.val.1).marked z i).property
  rw [empty p hp] at e
  exact notMem_empty _ e

variable (group : Marked W k l N x f B h T J names pos a j day)
include group

theorem marked_lane (p : ↥T) (hp : p ∈ J) (z : Fin 11) (i : Fin (compulsory (f z))) :
    names p (pos.marker a) = (h p.val.1).listing.names p.val.2 z (.inr (.inr i)) ∧
      day (pos.marker a) = time z ((f z).getD 0) := by
  rcases group.mode with ⟨empty,_⟩|⟨c,dt,yes⟩
  · exact False.elim (empty_lanes W k l N f B h T J empty p hp z i)
  have mem : (h p.val.1).listing.names p.val.2 z (.inr (.inr i)) ∈ (h p.val.1).forced z :=
    ((h p.val.1).marked z i).property
  rw [(yes p hp).1,singletonAt] at mem
  split at mem
  · rename_i e
    subst c
    exact ⟨(mem_singleton.mp mem).symm,dt⟩
  exact False.elim (notMem_empty _ mem)

theorem placement (sorted : Monotone day) (entries : EntryClock l N f y pos day) :
    Placement k W.layout.first.val l N f B h T J names pos := by
  rcases group.mode with ⟨empty,_⟩|⟨c,dt,yes⟩
  · exact .inl empty
  refine .inr ⟨c,a,?_,fun p hp => (yes p hp).1⟩
  intro z lt i
  apply lt_of_not_ge
  intro ge
  have le := sorted ge
  rw [entries,dt] at le
  unfold time at le
  omega
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.empty_lanes
#print axioms MarkerTerms.Menus.Book.Run.marked_lane
#print axioms MarkerTerms.Menus.Book.Run.placement
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
