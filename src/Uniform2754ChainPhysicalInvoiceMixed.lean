import Uniform2754ChainPhysicalInvoiceFit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

def mixedTargets : Prices exactRows :=
  { Prices.targets exactRows with warm := 946931/1000, late := 870209284/2^20 }

theorem mixedRoom :
    mixedTargets.warm - (Prices.targets exactRows).warm = 26834/1000 ∧
    mixedTargets.total ≤ 4632509/1000 ∧
    (4632509/1000:ℚ) + 1011982/1000 + 5933487285/10^7 = 62378397285/10^7 := by
  unfold mixedTargets Prices.total Prices.targets
  norm_num

theorem mixedFit (h : Inputs mixedTargets)
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep Prices.room.1 ?_
  linarith only [mixedRoom.2.1,mixedRoom.2.2]
#print axioms mixedFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
