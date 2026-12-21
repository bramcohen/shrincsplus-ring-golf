import Uniform2754OrderedDebitLedger
import Uniform2754OrderedPhysicalTail

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000


def startDay (x : Row) : ℕ := if x.1 = 0 then 26 else 32
def rowWeight (x : Row) := Link.cellWeight (width x) (x.2.2-1) (startDay x)
def projection (x : Row) : ℚ :=
  rowWeight x * (Load.unitCap (width x) *
    ∑ d ∈ cuts (startDay x), dateRate (width x) x.2.2 d) * 2^20

theorem dates_agree {proj : Selector} {x : Row} {z : ℕ × Fin 9} (h : z ∈ rows proj x) :
    Link.cellWeight (width x) (x.2.2-1) z.1 = rowWeight x ∧
    cuts z.1 = cuts (startDay x) := by
  unfold rows at h
  have day := (mem_product.mp (mem_filter.mp h).1).1
  unfold rowWeight Link.cellWeight cuts startDay
  by_cases hx : x.1 = 0
  · rw [if_pos hx] at day
    simp [if_pos hx,if_pos (mem_Ico.mp day).2,and_self]
  rw [if_neg hx] at day
  simp [if_neg hx,if_neg (not_lt.mpr (mem_Ico.mp day).1),and_self]

theorem row_bound (proj : Selector) (x : Row) (early : Terminal12 (width x) x.2.2) :
    bill proj x physical ≤ projection x := by
  have hw : 0 ≤ rowWeight x := by
    unfold rowWeight Link.cellWeight
    split <;> exact weightBy_nonneg _ _ _
  have hi : ∀ d ∈ cuts (startDay x), d ≤ 44 := by
    intro d hd
    unfold cuts at hd
    split at hd <;> simp at hd <;> omega
  have h := physical_bound (width x) x.2.2 (rows proj x) _ hi early
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hw) (show (0:ℚ) ≤ 2^20 by norm_num))
  unfold bill
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro z hz
  unfold physical
  rw [(dates_agree hz).1,(dates_agree hz).2]

def Rounded : Prop :=
  ∀ x ∈ EndTable.reserveCells, rowWeight x ≠ 0 → projection x ≤ ticks x 0

theorem physical_of_terminal (proj : Selector) (rounding : Rounded)
    (early : ∀ x ∈ EndTable.reserveCells, rowWeight x ≠ 0 → Terminal12 (width x) x.2.2) :
    PhysicalBound proj := by
  intro x hx
  by_cases hz : rowWeight x = 0
  · have zero : bill proj x physical = 0 := by
      unfold bill
      apply sum_eq_zero
      intro z h
      rw [(dates_agree h).1,hz,zero_mul,zero_mul]
    rw [zero]
    exact Nat.cast_nonneg _
  exact (row_bound proj x (early x hx hz)).trans (rounding x hx hz)

#print axioms row_bound
#print axioms physical_of_terminal
end
end Uniform2754.PriceBridge.OrderedReserve
