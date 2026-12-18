import Uniform2754ChainPhysicalInvoiceBatched
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

def factoredTargets : Prices exactRows :=
  { Prices.targets exactRows with terminal := 114271053/10^6, warm := 963657/1000, late := 870209284/2^20 }

theorem factoredRoom :
    factoredTargets.warm - (Prices.targets exactRows).warm = 43560/1000 ∧
    factoredTargets.total ≤ 4645927147/1000000 ∧
    (4645927147/1000000:ℚ) + 1011982/1000 + 5799305815/10^7 = 62378397285/10^7 := by
  unfold factoredTargets Prices.total Prices.targets
  norm_num

theorem factoredFit (h : Inputs factoredTargets)
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep Prices.room.1 ?_
  linarith only [factoredRoom.2.1,factoredRoom.2.2]
#print axioms factoredFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

