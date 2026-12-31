import Uniform2754ChainPhysicalInvoiceBudget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
def exactRows : Quote := fun j k i => occurrenceCost (deepAt j.val) k (i.val+1)
theorem exactValid : Valid exactRows := fun _ _ _ _ _ => le_rfl
def totalCost (X : Quote) := ∑ i,cost X i
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
