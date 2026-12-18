import Uniform2754OrdinaryHistoryProbePickAdjPremium
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


theorem plainRoots (K : Finset H) : regularSend (Paired.rootGroup K) := by
  intro j a i r e
  unfold Paired.rootGroup at e
  split at e <;> contradiction

theorem keepSend (h : regularSend g) (b : ℕ) (r : H → Choice) (mark : H → Bool)
    (good : ∀ j,(r j).radius=1 ∨ (r j).radius=2) :
    regularSend (fun j => (g j).after b (r j) (mark j)) := by
  intro j a i k e
  dsimp only [Status.after] at e
  split at e
  · exact h j a i k e
  split at e
  · contradiction
  rw [←(Status.released.inj e).2.2.1]
  exact good j

theorem keepPlain (h : regularSend g) (b : ℕ) (r : H → Run) (mark : H → Bool) :
    regularSend (fun j => (g j).after b (.plain (r j)) (mark j)) := by
  apply keepSend h b (fun j => Choice.plain (r j)) mark
  intro j
  simp only [Choice.radius]
  split <;> simp

#print axioms keepPlain
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
