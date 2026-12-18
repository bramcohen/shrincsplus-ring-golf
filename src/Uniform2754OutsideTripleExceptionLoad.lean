import Uniform2754OutsideTripleExceptionOffer
import Uniform2754OutsideTripleLoadBandLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {i : Fin n}

theorem capFor {Q : ℕ} {c : ℚ} (cost : NearCost Q c) : NearCap k t r i Q c := by
  intro x U nn pin rate paid ht hn
  let P : LoadBand Q k t r U 0 12 := localHalfQ nn (fun _ he _ l h hit =>
    fillRate nn pin rate he (silent paid he l h hit))
  rw [←emptyHistory k t r U]
  exact loadNear cost nn P ht hn

theorem cap25 : NearCap k t r i 25 (1/64) := by
  intro x U nn pin rate paid ht hn
  refine capFor cost25 nn pin ?_ paid ht hn
  simpa only [Nat.cast_ofNat] using rate

#print axioms capFor
#print axioms cap25
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
