import HeavyRunInstall2752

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

def ByDate := Monotone (fun w => (Register.site W A R ord w).role.date)

def EntryDates := ∀ z i, (Register.site W A R ord (pos.entry z i)).role.date =
  time z (prior ((y z).2 (.inr (.inl i))).1)

include data read in
theorem build_base (pl : Placement k W.layout.first.val l N f B h T J names pos)
    (sorted : ByDate W R A ord) (entries : EntryDates W l N f y R A pos ord)
    (size : I.q = q) (width : 2 ≤ I.u)
    (live : ∀ i, 1024 < I.u * 2^(W.layout.atSite i).role.date)
    (cut : ∀ i, D i ≤ I.q)
    (desc : ∀ r, Cases k W.layout.first.val l N f B h T names pos deny
      (fun w => D (ord w).val) r) :
    Register.Base W J names I D A R ord deny := by
  refine ⟨size,width,live,cut,?_⟩
  refine deductions k W.layout.first.val l N x f B h T S v y s d t J names pos data read ?_
    (past_forced k W.layout.first.val l N f B h T J names pos pl) deny _ desc
  intro z w lt a i
  apply lt_of_not_ge
  intro ge
  have le := sorted ge
  change (Register.site W A R ord (pos.entry z i)).role.date ≤
    (Register.site W A R ord (pos.entry w a)).role.date at le
  rw [entries,entries,time,time] at le
  omega
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.build_base
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
