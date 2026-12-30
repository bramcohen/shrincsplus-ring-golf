import HeavySlotEarlier2752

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
open Register
variable (I : Uniform2752InteriorBandRates.Inputs) (D : X → ℕ)
  (ord : Fin m ≃ ↥(A ∪ R)) (deny : Fin m → ↥T → Finset (Fin q))
  (base : Register.Base W J names I D A R ord deny)
  (loc : W.Located k l N f B T t (Ledger.basis I W.layout D) R A J names base.zero.install)
  (edge : ∀ z y, W.edge z y = Destination.physicalEdge (W.layout.atSite z) (W.layout.atSite y))
open Sequence

def Classes :=
  (∀ r, D (ord r).val = 0 ∨ (∃ i, r = pos.marker i) ∨ (∃ z i, r = pos.entry z i)) ∧
  Nonempty (ClassOrder W D (A ∪ R) ord pos.marker 0) ∧
  ∀ z, Nonempty (ClassOrder W D (A ∪ R) ord (pos.entry z) (l z).fromState.1.val)

variable (sorted : Ordered W D (A ∪ R) ord)
  (classes : Classes W l N f R A pos D ord)
include sorted classes in
theorem choose_deny :
    ∃ denied : Fin m → ↥T → Finset (Fin q), ∀ r,
      Cases k W.layout.first.val l N f B h T names pos denied (fun w => D (ord w).val) r := by
  have pick (r : Fin m) : ∃ g : ↥T → Finset (Fin q),
      Cases k W.layout.first.val l N f B h T names pos (fun _ => g) (fun w => D (ord w).val) r := by
    rcases classes.1 r with zero|⟨i,rfl⟩|⟨z,i,rfl⟩
    · exact ⟨fun _ => ∅,.inl ⟨rfl,zero⟩⟩
    · obtain ⟨c⟩ := classes.2.1
      refine ⟨refused k l N f B T names pos i,.inr (.inl ⟨i,rfl,rfl,?_⟩)⟩
      simpa only [Nat.zero_add,earlierMarks] using deduction sorted c i
    obtain ⟨c⟩ := classes.2.2 z
    exact ⟨fun p => excluded pos z i ((h p.val.1).listing.names p.val.2),
      .inr (.inr ⟨z,i,rfl,rfl,deduction sorted c i⟩)⟩
  choose g hg using pick
  exact ⟨g,fun r => hg r⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.choose_deny
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
