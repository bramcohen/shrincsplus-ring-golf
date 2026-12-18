import Uniform2754OutsideTripleTierRates
import Uniform2754OutsideTripleExceptionDense
import Uniform2754OutsideTripleTensorAssignment
import Uniform2754OutsideTripleTwoPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n t : ℕ}

theorem terminalOffer (k : Fin 3) (ht : t ≤ 19) (r : Ticket) (i : Fin n)
    (F : Ticket → (Fin n → Terminal) → ℚ) (pos : ∀ x z, 0 ≤ F x z)
    (hn : n ≤ 28) :
    mass (fun a => F (a i) (tag k ∘ a))
      (fun a => repair t k n a r ∧ Used (Event.tapes k a) (Event.path k r) (t+1) i) ≤
      1/64 * mass (fun a => F (a i) (tag k ∘ a))
        (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) :=
  denseOffer (fun _ => pos _ _) (exceptTerminal k ht r i F pos hn) (by omega) hn

theorem ticketOffer (k : Fin 3) (ht : t ≤ 34) (r : Ticket) (i : Fin n)
    (F : Ticket → ℚ) (pos : ∀ x, 0 ≤ F x) (hn : n ≤ 28) :
    mass (fun a => F (a i))
      (fun a => repair t k n a r ∧ Used (Event.tapes k a) (Event.path k r) (t+1) i) ≤
      1/64 * mass (fun a => F (a i))
        (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) :=
  denseOffer (fun _ => pos _) (exceptTicket k ht r i F pos hn) (by omega) hn

def offer (t j : ℕ) : Occurrence := fun k m a r =>
  guardEvent k m a r ∧ ∃ i : Fin m, i.val=j ∧
    Used (Event.tapes k a) (Event.path k r) (t+1) i

def repairedOffer (t j : ℕ) : Occurrence := fun k m a r =>
  repair t k m a r ∧ offer t j k m a r

private theorem eqv (k : Fin 3) (r : Ticket) (i : Fin n) (a : Bucket n) :
    offer t i.val k n a r ↔ guardEvent k n a r ∧
      Used (Event.tapes k a) (Event.path k r) (t+1) i := by
  refine and_congr_right fun _ => ⟨?_,fun u => ⟨i,rfl,u⟩⟩
  rintro ⟨j,h,v⟩
  exact Fin.ext h ▸ v

private theorem onTarget (k : Fin 3) (ht : t ≤ 19) (r : Ticket) (i : Fin n) (hn : n ≤ 28) :
    (avg fun a : Bucket n => Masks.ind (repairedOffer t i.val k n a r)) ≤
      1/64 * avg (fun a : Bucket n => Masks.ind (offer t i.val k n a r)) := by
  have h := terminalOffer k ht r i (fun _ z => Masks.ind (serves k r z))
    (fun _ _ => ite_nonneg zero_le_one le_rfl) hn
  unfold mass at h
  simp_rw [serves_iff] at h
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (h.trans ?_)
  · apply sum_le_sum
    intro a _
    rw [repairedOffer,eqv]
    unfold Masks.ind
    split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro a _
  rw [eqv]
  unfold Masks.ind
  split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto

theorem offerCost (k : Fin 3) (ht : t ≤ 19) (i : Fin n) (hn : n ≤ 28) :
    occurrenceCost (repairedOffer t i.val) k n ≤ 1/64 * occurrenceCost (offer t i.val) k n := by
  have h := avgMono (fun r => onTarget k ht r i hn)
  rw [avgTimes (1/64:ℚ),Paired.swapAvg,Paired.swapAvg
    (fun r a => Masks.ind (offer t i.val k n a r))] at h
  rw [occurrenceCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
    (fun a => avg (fun r => Masks.ind (offer t i.val k n a r))),mul_left_comm (1/64:ℚ)]
  exact mul_le_mul_of_nonneg_left h (Load.capPos _)

#print axioms offerCost
#print axioms ticketOffer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
