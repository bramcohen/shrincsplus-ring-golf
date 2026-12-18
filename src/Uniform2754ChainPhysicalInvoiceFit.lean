import Uniform2754ChainPhysicalInvoiceSplit
import Uniform2754SmallPanelComplete
import Uniform2754PairedLowComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

/-- All five prices are unscaled. The high-load branch is accounted for separately. -/
structure Inputs (p : Prices exactRows) : Prop where
  three : totalCost tripleRows ≤ p.three
  complete : totalCost otherRows ≤ p.complete
  incomplete : totalCost gapRows ≤ p.gap
  late : Edge.late * 10^6 ≤ p.late
  retained : (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000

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

#print axioms liveFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
