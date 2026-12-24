import Uniform2754OrdinaryHistoryProbePickBandsFinal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-- The supplier of the `four` hypothesis of the top theorems: per-band receipts
add up to a bound on the posted table of the computed net costs at cut 26. -/
theorem posted_le_of_bands {choose : Guide} {price : Band → ℚ}
    (receipts : ∀ j, tableCost (bill (netComputed choose) 26 j) ≤ price j/10^6) :
    tableCost (posted (netComputed choose) 26) ≤ (∑ j, price j)/10^6 := by
  apply (collectBill _ _).trans
  rw [sum_div]
  exact sum_le_sum fun j _ => receipts j

#print axioms posted_le_of_bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands
