import Uniform2753Budget
import Uniform2754ChainPhysicalInvoiceMixed
import Uniform2754SmallPanelComplete
import Uniform2754PairedLowComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem fit {p : Prices exactRows} (h : Inputs p) {hi : ℚ}
    (deep : largeBill (during deepRate) ≤ hi / 10^6)
    (cap : hi ≤ 273258277/10^5) (pool : p.total + hi ≤ 62378397285/10^7) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  have ready : Ledger2754.ClosedHigh.Screened p.total hi :=
    ⟨Reentry.Uniform2754.PairedLow.verified,
      physicalLow p h.three h.complete h.incomplete h.late h.retained,deep⟩
  exact _root_.Uniform2754.Small.Panel.allPagesFit ready cap pool

theorem liveFit (h : Inputs (Prices.targets exactRows))
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep Prices.room.1 ?_
  unfold Prices.total Prices.targets
  norm_num

theorem batchedFit (h : Inputs batchedTargets)
    (deep : largeBill (during deepRate) ≤ (batchedDeep) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep batchedDeepCap ?_
  linarith only [batchedRoom.2.1,batchedRoom.2.2.1,batchedRoom.2.2.2]

theorem factoredFit (h : Inputs factoredTargets)
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep Prices.room.1 ?_
  linarith only [factoredRoom.2.1,factoredRoom.2.2]

theorem mixedFit (h : Inputs mixedTargets)
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep Prices.room.1 ?_
  linarith only [mixedRoom.2.1,mixedRoom.2.2]

/-- Any redistribution satisfying the pooled cap is acceptable. -/
theorem pay2753 {p : Prices exactRows} (h : Inputs p) {hi : ℚ}
    (deep : largeBill (during deepRate) ≤ hi / 10^6)
    (cap : hi ≤ 273258277/10^5) (room : 0 ≤ room2753 p hi) :
    Ledger2754.ClosedHigh.Screened p.total hi ∧ p.total + hi ≤ 62378397285/10^7 :=
  ⟨⟨Reentry.Uniform2754.PairedLow.verified,
    physicalLow p h.three h.complete h.incomplete h.late h.retained,deep⟩,sub_nonneg.mp room⟩

theorem target2753 (h : Inputs quote2753)
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    Ledger2754.ClosedHigh.Screened quote2753.total (1011982/1000) ∧
      quote2753.total + 1011982/1000 ≤ 62378397285/10^7 :=
  pay2753 h deep (by norm_num) ((by norm_num : (0:ℚ) ≤ 584629566/10^6).trans reserve2753.1)

#print axioms liveFit
#print axioms batchedFit
#print axioms factoredFit
#print axioms mixedFit
#print axioms target2753
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
