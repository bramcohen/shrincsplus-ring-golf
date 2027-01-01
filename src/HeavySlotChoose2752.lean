import HeavySlotArrival2752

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
variable (ord : Fin m ≃ ↥(A ∪ R))
open Sequence

abbrev TicketSlot (l : Timeline) (N : Fin 5) (f : Setting) (xs : List Arc) (ys : List Marker) :=
  Pick xs ys ⊕ (Fin N.val ⊕ (Σ z : Fin 11, Paid.Recovery.Rank l f z))

def designated : TicketSlot l N f xs ys → Fin m :=
  Sum.elim pos.marker (Sum.elim pos.guard (fun u => pos.entry u.1 u.2))

def label (p : ↥T) (e : Pick xs ys ↪ Fin q) : TicketSlot l N f xs ys → Fin q :=
  Sum.elim e (Sum.elim (fun a => p.val.1.val.2.1 (.inr a))
    (fun u => ordinaryName k W.layout.first.val l N f B h p.val u.1 u.2))

theorem assign {Z : Type} (g : Z → Fin m) (inj : Function.Injective g)
    (value : Z → Fin q) (ok : Fin m → Fin q → Prop) (forced : ∀ a, ok (g a) (value a))
    (rest : ∀ w, (∀ a, g a ≠ w) → ∃ i, ok w i) :
    ∃ v : Fin m → Fin q, (∀ a, v (g a) = value a) ∧ ∀ w, ok w (v w) := by
  have single (w : Fin m) : ∃ i, ok w i ∧ ∀ a, g a = w → i = value a := by
    by_cases h : ∃ a, g a = w
    · obtain ⟨a,rfl⟩ := h
      exact ⟨value a,forced a,fun b eq => congrArg value (inj eq).symm⟩
    have no : ∀ a, g a ≠ w := fun a e => h ⟨a,e⟩
    obtain ⟨i,hi⟩ := rest w no
    exact ⟨i,hi,fun a e => False.elim (no a e)⟩
  choose v hv using single
  exact ⟨v,fun a => (hv (g a)).2 a rfl,fun w => (hv w).1⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.assign
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
