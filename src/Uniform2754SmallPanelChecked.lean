import Uniform2754SmallPanelActive
import Uniform2754ChainBinsShape4
import Uniform2754ChainBinsShape5
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29
open Reentry Reentry.ChainBins.Spill.Batch
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000
set_option Elab.async false

theorem checked (m : Pending) : ChainDetailed.Checks Page.Dataset.store :=
  active shape4 shape5 m

theorem checkedFits (m : Pending) {lo hi : ℚ}
    (screened : Ledger2754.ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  activeFits shape4 shape5 m screened high pool
#print axioms checked
#print axioms checkedFits
end Uniform2754.Small.Panel
