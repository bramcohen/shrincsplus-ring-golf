import Uniform2754ChainBandsPostedRetained
import Uniform2754ChainRadiusProofJointLedger
import Uniform2754ChainRadiusProofTenBudget

/-! UNTESTED. The `four` hypothesis of the top theorems at the guide that has duty
decks: the posted table at cut 26 is bounded by the retained band amounts of the
direct tables and either of the two decks. Both decks are `Radius.deck`; the
pruned deck and the charged deck of the ten menus are different decks, so each
gets its own statement. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

theorem four_at_pruned :
    tableCost (posted (netComputed PhysicalSum.ChainRim.guide) 26) ≤ (∑ j, amount PhysicalSum.ChainRim.PackedRow.candidate prunedDeck j)/10^6 :=
  posted_le_retained PhysicalSum.ChainRim.PackedRow.validated prunedDue

theorem four_at_charged :
    tableCost (posted (netComputed PhysicalSum.ChainRim.guide) 26) ≤ (∑ j, amount PhysicalSum.ChainRim.PackedRow.candidate chargedDeck j)/10^6 :=
  posted_le_retained PhysicalSum.ChainRim.PackedRow.validated tenDue

theorem amount_sum_le {unit : ℕ} (hu : 0 < unit) (E : LossDeck) :
    (∑ j, amount PhysicalSum.ChainRim.PackedRow.candidate E j) ≤
      directPrice unit (fun _ q d => PhysicalSum.ChainRim.PackedRow.directWord q d) + dutyPrice E := by
  have h : retainedPrice PhysicalSum.ChainRim.PackedRow.candidate E ≤
      directPrice unit (fun _ q d => PhysicalSum.ChainRim.PackedRow.directWord q d) + dutyPrice E + 123/1000 :=
    combinedPrice hu (fun _ q d => PhysicalSum.ChainRim.PackedRow.directWord q d) E
  unfold retainedPrice at h
  linarith only [h]

#print axioms four_at_pruned
#print axioms four_at_charged
#print axioms amount_sum_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
