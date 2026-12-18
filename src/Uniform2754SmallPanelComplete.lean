import Uniform2754SmallPanelChecked
import Uniform2754SmallPanelLoad9
import Uniform2754SmallPanelLoad10
import Uniform2754SmallPanelLoad11
import Uniform2754SmallPanelLoad12
import Uniform2754SmallPanelLoad13
import Uniform2754SmallPanelLoad14
import Uniform2754SmallPanelLoad15
import Uniform2754SmallPanelLoad16
import Uniform2754SmallPanelLoad17
import Uniform2754SmallPanelLoad18
import Uniform2754SmallPanelLoad19
import Uniform2754SmallPanelLoad20
import Uniform2754SmallPanelLoad21
import Uniform2754SmallPanelLoad22
import Uniform2754SmallPanelLoad23
import Uniform2754SmallPanelLoad24
import Uniform2754SmallPanelLoad25
import Uniform2754SmallPanelLoad26
import Uniform2754SmallPanelLoad27
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29
open Reentry
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000
set_option Elab.async false

theorem pendingPaid : Pending := by
  intro q lo hi
  interval_cases q
  · exact Book.load9
  · exact Book.load10
  · exact Book.load11
  · exact Book.load12
  · exact Book.load13
  · exact Book.load14
  · exact Book.load15
  · exact Book.load16
  · exact Book.load17
  · exact Book.load18
  · exact Book.load19
  · exact Book.load20
  · exact Book.load21
  · exact Book.load22
  · exact Book.load23
  · exact Book.load24
  · exact Book.load25
  · exact Book.load26
  · exact Book.load27

theorem allPages : ChainDetailed.Checks Page.Dataset.store := checked pendingPaid

theorem allPagesFit {lo hi : ℚ}
    (screened : Ledger2754.ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  checkedFits pendingPaid screened high pool
#print axioms allPages
#print axioms allPagesFit
end Uniform2754.Small.Panel
