import HeavyRunAssembly2752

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

include loc edge in
theorem all_paid (pay : Exits W J names I A R ord k (fun p => (unpack q (t p)).1)
      (fun p => (unpack q (t p)).2)
      (centralCost W k l N f B T t (Ledger.basis I W.layout D) R A J names base.zero.install)
      (credit W names I A R ord mark)) :
    PaidSteps W k l N f B T t (Ledger.basis I W.layout D) R A J names (base.full pay).install mark I := by
  refine ⟨fun p hp w => base.central pay w p hp,?_,?_⟩
  · exact fun p hp r w mk lt eq => base.near pay w p hp r mk lt eq
  intro p hp r w next mem a own
  exact (base.full pay).marker (Event.path k (unpack q (t p)).2) edge (names p)
    w r next.2.2.1 next.1 next.2.2.2 mem a own (loc.physical p hp r) (loc.physical p hp w)

include loc in
theorem placed (pay : Exits W J names I A R ord k (fun p => (unpack q (t p)).1)
      (fun p => (unpack q (t p)).2)
      (centralCost W k l N f B T t (Ledger.basis I W.layout D) R A J names base.zero.install)
      (credit W names I A R ord mark)) :
    W.Located k l N f B T t (Ledger.basis I W.layout D) R A J names (base.full pay).install :=
  ⟨loc.early,loc.date,loc.physical,loc.keep,loc.pointAt⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.all_paid
#print axioms MarkerTerms.Menus.Book.Run.placed
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
