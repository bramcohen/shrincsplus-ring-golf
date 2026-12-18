import Uniform2754OutsideTripleExceptionOffer
import Uniform2754OutsideTripleDepleteNear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {i : Fin n} {W : Bucket n → ℚ}

theorem capDense : NearCap k t r i 30 (1/64) := by
  intro x U nn pin rate paid ht hn
  refine denseNear nn ?_ ht hn
  intro e he low
  refine fillRate nn pin rate he ?_
  intro h
  rw [nearToken paid he h] at low
  exact (by decide : ¬ lower (0,1) < 512) low

/-- All paid helper tickets are allowed, regardless of the distribution
of the next target turn under the remaining history. -/
theorem denseOffer (nn : ∀ a, 0 ≤ W a) (rate : ExceptRates k t r W i 30)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ Used (Event.tapes k a) (Event.path k r) (t+1) i) ≤
      1/64 * mass W (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) :=
  offerPrice nn rate capDense le_rfl (by norm_num) ht hn

#print axioms denseOffer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
