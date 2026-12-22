import Uniform2754SmallDueAudit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


abbrev priceDue (D : QuotesByLoad) :=
  Bands.Cohorts.ChainRim.deck (Bands.Cohorts.ChainRim.continuation D)
    (Bands.Cohorts.ChainRim.onLast D)

/-- Shared guide across all five bands. Both input prices include their own
    truncations. The outside price is in full units, with no baseline deduction. -/
theorem ordinaryBill [Fact _root_.Uniform2754.WarmReplay] {choose : Guide} {Y : Band → Tables} {D : QuotesByLoad}
    {outside : ℚ} (plain : Audit choose Y) (duty : invoice choose D)
    (rest : tableCost otherLayers * 10^6 ≤ outside) :
    smallBill deepRate ≤ (Bands.Cohorts.ChainRim.retainedPrice Y (priceDue D) + outside) / 10^6 := by
  have h := Bands.Cohorts.ChainRim.retained (direct plain) (fromInvoice duty)
  rw [actual_split, retained_exact, le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),
    add_mul, div_mul_cancel₀ _ (by norm_num)]
  exact add_le_add h rest
#print axioms ordinaryBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
