import HeavyTieRules2752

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
include data read loc edge in
theorem chronology
    (sorted : ByDate W R A ord) (entries : EntryDates W l N f y R A pos ord)
    (kind : Status W k l N x f B h T near J names pos mark base.zero.install.date)
    (tab : Table W k l N f B h T t (Ledger.basis I W.layout D) R A J names base.zero.install pos)
    (sink : ∀ r ∈ R, (W.layout.atSite r).role.root = none)
    (age : ∀ r, mark = some r → ∃ a, base.zero.install.date r = I.j+1+a ∧
      a ≤ if I.triple then 1 else 5)
    (wide : I.u = 16 ↔ k = 0) (width : I.u = Event.width k)
    (bound : ∀ p ∈ J, MiddleBand.peak k (unpack q (t p)).1 (unpack q (t p)).2
      (MiddleBand.survivors k (unpack q (t p)).1 (unpack q (t p)).2) ≤ I.e) :
    W.Chronology k l N x f B h T S y t (Ledger.basis I W.layout D) R near A (xs,ys) J := by
  obtain ⟨pl,slots⟩ := install_mark W k l N x f B h T S v y s d t (Ledger.basis I W.layout D) R near A J
    names base.zero.install data pos mark (fun w => (W.layout.atSite (ord w).val).limit)
    sorted entries kind
  have rules := layout_rules W k l N x f B h T S v y s d t (Ledger.basis I W.layout D) R near A J names
    base.zero.install data pos read mark slots loc tab I kind sorted sink age
  exact install W k l N x f B h T S v y s d t R near A J names data pos read mark I D ord deny
    base loc edge slots rules pl sorted wide width bound
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.chronology
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
