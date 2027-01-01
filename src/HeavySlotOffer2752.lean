import HeavySlotCohort2752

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
open NearArc Target
variable (j : ℕ) (hj : j < 36) (H : ↥B → Reference q k j l f)
  (tag : Fin 7) (c : List Arc → ℕ) (G : ℚ)

def frontUnit (v : Data) (near : Bool) (tag : Fin 7) :=
  (1/2:ℚ)^near.toNat * WordTariff.mass v tag

def Offer :=
  ∃ (X : Type) (fin : Fintype X) (dec : DecidableEq X),
    letI := fin
    letI := dec
    ∃ (W : Book X) (rep : ↥T) (I : Uniform2752InteriorBandRates.Inputs)
      (K : Uniform2752InteriorBandRates.Consts) (V : Ledger.Vectors I.j) (D : X → ℕ)
      (rates : W.Rates I K V D k (unpack q (t rep)).1 (unpack q (t rep)).2
        v f free (Paid.masks k l x f y) N.val G),
      W.layout.first.val = j ∧ W.cells = c ∧ W.height W.layout.first = WordTariff.mass v tag ∧
      (∀ z ∈ line W.layout.first free (Paid.masks k l x f y), W.height z = Paid.unitRate v z.val) ∧
      ∀ (h' : ↥B → Reference q k W.layout.first.val l f) (early : W.layout.first.val < 36),
        Modes W k l N x f free B h' T near univ early →
        Facts W k l N x f free B h' T v y d t near rep I K V D rates

theorem charge_offer
    (gate : ∀ a r, s.gate j a r → Event.regular k a r ∧ Paid.prior k j a r)
    (group : Cohort k l N x f free B near j hj H tag)
    (actual : Rows k j l N x f B H T S v y s d t)
    (ready : Offer k l N x f free B T v y d t near j tag c G) :
    Paid.Charged k j l N x f free v B c S y T
      (frontUnit v near tag * (G/2048)^N.val) G := by
  obtain ⟨Y,fin,dec,ready⟩ := ready
  letI : Fintype Y := fin
  letI : DecidableEq Y := dec
  obtain ⟨U,rep,I,K,V,D,rates,start_eq,cells,height,rate,facts⟩ := ready
  subst j
  subst c
  have mode := cohort_modes U k l N x f free B H T near tag hj group
  exact common_charge U k l N x f free B H T S v y s d t near actual rep I K V D rates
    (facts H hj mode) gate (by rw [height]; rfl) rate
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.charge_offer
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
