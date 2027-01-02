import Uniform2752LargeFirstReadPrice
import Uniform2752LargeFirstAllowance

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {L : Type} [Fintype L] (p : Tariff) (k : Fin 3) (q j : ℕ)
    (t : Timeline) (n : ℕ) (r : Ticket) (c : Change) (front : ℚ)
    (w : Weights k q L) (labels : L → Fin 11 → Option (Fin q))

def readBudget : Prop :=
  ∀ x, let N := p.historyMask k t (Event.path k r) c x
    p.shiftCost k q j t n (Event.path k r) c x = p.appliedCost k q j t n c N →
    (∑ v, ∑ l, w v N l * ∏ z, (p.blockReads k t r v c (labels l) x z : ℚ)) ≤
      front * ((∏ z, p.readPrice k j t c z (N z)) * p.shiftFactor k q t n)

theorem allowance_of_reads (h : p.readBudget k q j t n r c front w labels) :
    p.allowance k q j t n r c front w labels := by
  intro x N hx
  have le := mul_le_mul_of_nonneg_left (h x hx)
    (Nat.cast_nonneg (α := ℚ) (Fintype.card (Pads t c)))
  refine le_trans (le_of_eq ?_) (le.trans_eq ?_)
  · rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [copies_reads,← pad_volume,Nat.cast_mul,Nat.cast_prod]
    ac_rfl
  rw [mul_left_comm _ front,← mul_assoc (Fintype.card (Pads t c) : ℚ),← moves_price]
  ac_rfl

#print axioms allowance_of_reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
