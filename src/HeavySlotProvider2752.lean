import HeavySlotOffer2752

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
variable (L : Finset (Index k l N q)) (D : Finset (List Arc)) (n : List Arc → ℕ)

def Provider :=
  ∀ (f free : Setting) (B : Finset (Index k l N q)), B ⊆ L →
    ∀ (H : ↥B → Reference q k j l f) (near : Bool) (tag : Fin 7),
    Cohort k l N x f free B near j hj H tag →
    ∀ y : History l f, let T := Paid.rows k j s l N d x f B H y
    T.Nonempty → ∀ t : ↥T → Trials (Fin q),
      Rows k j l N x f B H T S v y s d t → Offer k l N x f free B T v y d t near j tag c G

theorem from_provider
    (provider : Provider k l N x S v s d j hj c G L)
    (gate : ∀ a r, s.gate j a r → Event.regular k a r ∧ Paid.prior k j a r)
    (blocked : ∀ a r, s.gate j a r → Meeting.blocked k a r j) (nn : 0 ≤ G)
    (sub : B ⊆ L) (live : L ⊆ liveSet s k j l D n c N d x S)
    (refs : ∀ i : ↥B, Refers k j l N x f i.val (H i)) (group : Cohort k l N x f free B near j hj H tag) :
    ColumnBound s k j l c N d x S v f free (Reference.word k x) B (fun i => (H i).listing)
      (frontUnit v near tag * (G/2048)^N.val) := by
  refine Paid.column_of_tables k j s l N d x f free v B H c S _ G refs blocked ?_ ?_
  · unfold frontUnit WordTariff.mass
    positivity
  intro y
  dsimp only
  intro rows_live trials ht
  have actual := rows_of_live k j l N x f B H _ S v y s d trials D n c (sub.trans live) refs ht
  have ready := provider f free B sub H near tag group y rows_live trials actual
  exact charge_offer k l N x f free B _ S v y s d trials near j hj H tag c G gate group actual ready
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.from_provider
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
