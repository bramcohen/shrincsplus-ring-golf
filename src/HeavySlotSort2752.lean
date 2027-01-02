import HeavySlotDesign2752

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
open Sequence
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)
variable (sinks : Sinks (plan v k l f) N.val ≃ ↥R)

def numbering (z : Fin 11) :
    Paid.Recovery.Rank l f z ≃ Fin (plan v k l f z).extra :=
  ((draws (turn l f y z)).choose).trans (finCongr (by
    change (l z).count.val - compulsory (f z) = (l z).count.val - (f z).isSome.toNat
    cases f z <;> rfl))

theorem turn_le (z : Fin 11) (i j : Paid.Recovery.Rank l f z)
    (lt : numbering k l f v y z i < numbering k l f v y z j) :
    turn l f y z i ≤ turn l f y z j := by
  let e := (draws (turn l f y z)).choose
  have rank : e i < e j := lt
  have le := (draws (turn l f y z)).choose_spec rank.le
  change turn l f y z (e.symm (e i)) ≤ turn l f y z (e.symm (e j)) at le
  simpa only [Equiv.symm_apply_apply] using le

def sortedSinks : Raw l N f ≃ ↥R :=
  (Equiv.sumCongr (Equiv.refl (Fin N.val))
    (Equiv.sigmaCongrRight (numbering k l f v y))).trans sinks

theorem sink_sites
    (guards : ∀ i, (W.layout.atSite (sinks (.inl i)).val).role = .guard)
    (arrivals : ∀ z i, ∃ a, (W.layout.atSite (sinks (.inr ⟨z,i⟩)).val).role = .arrival a ∧
      a.val = turn l f y z ((numbering k l f v y z).symm i)) :
    SinkSites W l N f y R (sortedSinks k l N f v y R sinks) := by
  refine ⟨guards,?_⟩
  intro z i
  obtain ⟨a,h,e⟩ := arrivals z (numbering k l f v y z i)
  rw [Equiv.symm_apply_apply] at e
  exact ⟨a,h,e⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.turn_le
#print axioms MarkerTerms.Menus.Book.Run.sink_sites
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
