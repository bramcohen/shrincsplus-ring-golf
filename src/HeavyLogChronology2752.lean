import HeavyLogCovers2752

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
theorem chronology_of_visits (lists : PairKey)
    (pos : Positions l N f lists.1 lists.2 m)
    (read : Decodes k W.layout.first.val l N f B h T J names pos)
    (ok : W.VisitProof k l N x f B h T S y t b R near A J names u tested release start) :
    W.Chronology k l N x f B h T S y t b R near A lists J := by
  refine ⟨Log.State m (Fin q),u.process,names,pos,tested,read,?_⟩
  have each : ∀ g ∈ J.image names,
      Nonempty (Covered k W.layout.first.val l N x f B h T S y t u.process J names near tested g) := by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact W.covered_at k l N x f B h T S y t b R near A J names u tested release start ok p hp
  exact ⟨fun g hg => Classical.choice (each g hg)⟩
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.chronology_of_visits
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
