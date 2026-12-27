import Uniform2752LocalFourSecond
import Uniform2752LocalFourRow
import Uniform2754OrdinaryHistoryProbePickFundedLedger

/-! Statement and proofs; built by the lead before landing.

LocalFour section 6: sum once. `averaged_localFour_full` is `averaged_localFour` with both premises
discharged, for `3 ≤ n ≤ 28`. `fourLedgerRow` is `fourLedger` with the averaged row bound for
`limitedRow` in place of `BoardChecks`; `localFour26` is `numerical26` for the cost `localFour
choose`: if the table of `localFour choose` at cut 26 costs at most `x/10^6`, then the actual
four-way table costs at most `(x+123/1000)/10^6`. -/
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

theorem averaged_localFour_full (choose : Guide) (k : Fin 3) (n : ℕ) (l : 3 ≤ n) (h : n ≤ 28)
    (d : Fin 4) : AveragedRowBound k n d (limitedRow (localFour choose k n d)) :=
  averaged_localFour choose k n l h d (averaged_second choose k n d l h)

theorem fourLedgerRow (C : Costs)
    (p : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      (∀ m g r b,0 ≤ C k n d m g r b) ∧ AveragedRowBound k n d (limitedRow (C k n d)))
    (cut : ℕ) {z : ℚ} (hz : 1 ≤ z) :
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
  refine (averagedCostReplay k _ d _ (limitedLow nn) check).trans ?_
  exact mul_le_mul_of_nonneg_left (omitRaw (widthOK k)
    (by rw [Fintype.card_fin];exact hi) cut hz d _) (Load.capPos k)

theorem localFour26 (choose : Guide) {x : ℚ}
    (receipt : tableCost (posted (localFour choose) 26) ≤ x/10^6) :
    tableCost actualFour ≤ (x+123/1000)/10^6 := by
  rw [add_div]
  refine (fourLedgerRow (localFour choose) ?_ 26 (by norm_num : (1:ℚ) ≤ 1664)).trans
    (add_le_add receipt error26)
  intro k n lo hi d
  exact ⟨fun m g r b => localFour_nonneg choose k n d m g r b,
    averaged_localFour_full choose k n lo hi d⟩

#print axioms averaged_localFour_full
#print axioms fourLedgerRow
#print axioms localFour26
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
