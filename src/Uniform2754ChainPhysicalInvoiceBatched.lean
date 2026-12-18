import Uniform2754ChainPhysicalInvoiceFit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

def batchedTargets : Prices exactRows :=
  { Prices.targets exactRows with warm := 951624/1000, late := 870209284/2^20 }

theorem batchedRoom :
    batchedTargets.warm - (Prices.targets exactRows).warm = 31527/1000 ∧
    batchedTargets.total ≤ 4637202/1000 ∧
    (4637202/1000:ℚ) + 1011982/1000 + 5886557285/10^7 = 62378397285/10^7 := by
  unfold batchedTargets Prices.total Prices.targets
  norm_num

theorem batchedFit (h : Inputs batchedTargets)
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep Prices.room.1 ?_
  linarith only [batchedRoom.2.1,batchedRoom.2.2]
#print axioms batchedFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
