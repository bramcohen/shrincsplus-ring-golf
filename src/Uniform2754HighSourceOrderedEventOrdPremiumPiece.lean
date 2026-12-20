import Uniform2754ChainRepairPhysicalPiece
import Uniform2754HighSourceOrderedEventOrdPremiumTransition

/-! Exchange the target and bucket averages in the physical piece.
Regularity of a complete class supplies every requested block day. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open OrbitLimits.Suffix.AnyCut Return.OrbitBill

def physicalEvent (k : Fin 3) (q j : ℕ) (m : Fin 9) (x : Ticket) (v : Bucket q) :=
  completeClass j (Forest.Physical.span j) (Forest.Physical.span_le j) m k q v x

theorem physical_valid (k : Fin 3) (q j : ℕ) (m : Fin 9) (x : Ticket)
    (v : Bucket q) (hv : physicalEvent k q j m x v)
    (i : ℕ) (hi : i < 11) (R : Finset (Fin 4)) :
    BlockValid k x (4*i) R v := by
  intro d _
  exact hv.1.1.1.1 _ (by have := d.isLt; omega)

theorem piece_avg (k : Fin 3) (q j : ℕ) (m : Fin 9) :
    Forest.Physical.piece k q j m =
      Load.unitCap k * avg (fun x => probability (physicalEvent k q j m x)) := by
  unfold Forest.Physical.piece occurrenceCost probability physicalEvent avg
  simp only [← mul_div_assoc, ← sum_div, ← mul_sum]
  rw [sum_comm (s := (univ : Finset (Bucket q)))]
  ring

theorem piece_bound (k : Fin 3) (q j : ℕ) (m : Fin 9) (value : Ticket → ℚ) (price : ℚ)
    (hx : ∀ x, probability (physicalEvent k q j m x) ≤ value x)
    (hp : avg value ≤ price) :
    Forest.Physical.piece k q j m ≤ Load.unitCap k * price := by
  rw [piece_avg]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply le_trans _ hp
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => hx x) (Nat.cast_nonneg _)

#print axioms piece_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
