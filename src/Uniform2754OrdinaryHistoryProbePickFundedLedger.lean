import Uniform2754OrdinaryHistoryProbePickFundedBoard
import Uniform2754FinalOccurrence21
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness.Discount Ordinary2754.Second Full2754.Positive

open Pool (BatchData)
open Paired.History2754Arrival

def Ledger (C : Costs) := ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
  (∀ m g r b,0 ≤ C k n d m g r b) ∧ BoardChecks k n d (C k n d)

def posted (C : Costs) (cut : ℕ) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4,
    Load.unitCap k * rawKept (Event.width k) cut d (C k (i.val+1) d)

theorem fourLedger (C : Costs) (p : Ledger C) (cut : ℕ) {z : ℚ} (hz : 1 ≤ z) :
    tableCost actualFour ≤ tableCost (posted C cut) + tableCost (errorRate cut z) := by
  rw [←tablePlus]
  apply tableMono
  intro k i
  unfold actualFour posted errorRate
  by_cases low : i.val+1 ≤ 2
  · rw [if_pos low,if_pos low]
    have pos : 0 ≤ surcharge 7 cut z := mul_nonneg (by positivity) (errPos hz)
    exact le_add_of_nonneg_right (mul_nonneg (Load.capPos k) (mul_nonneg (by norm_num) pos))
  rw [if_neg low,if_neg low]
  have extra : Load.unitCap k * (4*surcharge 7 cut z) =
      ∑ _d : Fin 4,Load.unitCap k * surcharge 7 cut z := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  rw [extra,←sum_add_distrib]
  apply sum_le_sum
  intro d _
  rw [←mul_add]
  have lo : 3 ≤ i.val+1 := by omega
  have hi : i.val+1 ≤ 28 := by omega
  obtain ⟨nn,check⟩ := p k _ lo hi d
  refine (averagedCostReplay k _ d _ (limitedLow nn) (fromBoards k _ d _ lo hi check)).trans ?_
  exact mul_le_mul_of_nonneg_left (omitRaw (widthOK k)
    (by rw [Fintype.card_fin];exact hi) cut hz d _) (Load.capPos k)

theorem four26 (C : Costs) (p : Ledger C) {x : ℚ}
    (receipt : tableCost (posted C 26) ≤ x/10^6) :
    tableCost actualFour ≤ (x+123/1000)/10^6 := by
  rw [add_div]
  exact (fourLedger C p 26 (by norm_num : (1:ℚ) ≤ 1664)).trans (add_le_add receipt error26)

#print axioms four26
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
