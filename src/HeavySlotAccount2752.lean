import HeavySlotPhysical2752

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
open Target
variable (rep p : ↥T)
variable (I : Uniform2752InteriorBandRates.Inputs) (K : Uniform2752InteriorBandRates.Consts)
  (V : Ledger.Vectors I.j) (D : X → ℕ) {G : ℚ}
  (rates : W.Rates I K V D k (unpack q (t rep)).1 (unpack q (t rep)).2
    v f free (Paid.masks k l x f y) N.val G)

include data rates
theorem timeline_eq :
    physicalPath k (unpack q (t rep)).1 (unpack q (t rep)).2 I.j = l := by
  rw [← rates.selects.start]
  exact (data.trial rep).good.2.2.1

theorem account_exists :
    ∃ a : W.Account free (Paid.masks k l x f y) (plan v k l f) N.val G,
      a.b = Ledger.basis I W.layout D ∧ a.R = rates.R := by
  have transfer : ∀ l' : Timeline,
      physicalPath k (unpack q (t rep)).1 (unpack q (t rep)).2 I.j = l' →
      ∃ a : W.Account free (Paid.masks k l x f y) (plan v k l' f) N.val G,
        a.b = Ledger.basis I W.layout D ∧ a.R = rates.R := by
    rintro _ rfl
    exact ⟨W.install I K V D k _ _ v f free _ rates,rfl,rfl⟩
  exact transfer l (timeline_eq W k l N x f free B h T S v y s d t data rep I K V D rates)

theorem all_real (i : X) :
    Ledger.Physical (Event.path k (unpack q (t p)).2) W.layout.first (W.layout.atSite i) :=
  physical_at W k l N x f B h T S v y s d t data rep p i (rates.selects.physical i)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.timeline_eq
#print axioms MarkerTerms.Menus.Book.Run.account_exists
#print axioms MarkerTerms.Menus.Book.Run.all_real
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
