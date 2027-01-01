import HeavySlotOther2752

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
variable (provider : Provider k l N x S v s d j hj c G L)
  (gate : ∀ a r, s.gate j a r → Event.regular k a r ∧ Paid.prior k j a r)
  (blocked : ∀ a r, s.gate j a r → Meeting.blocked k a r j) (nn : 0 ≤ G)

include provider gate blocked nn in
theorem costs (live : L ⊆ liveSet s k j l D n c N d x S) :
    NearArc.Costs k j s l c N d x S v hj L ((G/2048)^N.val) :=
  ⟨basic_columns k l N x S v s d j hj c G L D n provider gate blocked nn live,
    waived_columns k l N x S v s d j hj c G L D n provider gate blocked nn live,
    forced_columns k l N x S v s d j hj c G L D n provider gate blocked nn live⟩

variable (R' : Bool → ℕ)

def Books :=
  ∀ (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k),
    (l 0).fromState.2 = 0 → ∀ S : Finset (Fin q), S.card = (l 0).fromState.1.val →
      Provider k l N x S v s d j hj c (R' (endFlag l)) (liveSet s k j l D n c N d x S)

include gate blocked in
theorem cost_from_books (e : ℕ) (b : Bool)
    (selected : Selected s k j e b D n c) (ordered : ∀ xs ∈ D, Enumerated xs)
    (books : Books k l v s j hj c D n R') :
    CostBound s k j e b l v R' := by
  refine NearArc.cost k j s e b l D n c v R' hj selected ordered ?_
  intro N d x start S card
  exact costs k l N x S v s d j hj c _ _ D n (books N d x start S card)
    gate blocked (by positivity) (Subset.rfl)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.costs
#print axioms MarkerTerms.Menus.Book.Run.cost_from_books
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
