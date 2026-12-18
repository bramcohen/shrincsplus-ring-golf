import Uniform2754SmallPanelAssembly
import Uniform2754ChainSupportAll
import Uniform2754SmallPanelLoad2
import Uniform2754SmallPanelLoad3
import Uniform2754SmallPanelLoad4
import Uniform2754SmallPanelLoad5
import Uniform2754SmallPanelLoad6
import Uniform2754SmallPanelLoad7
import Uniform2754SmallPanelLoad8
import Uniform2754SmallPanelLoad28
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29
open Reentry
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000
set_option Elab.async false

def Pending := ∀ q : ℕ, 9 ≤ q → q ≤ 27 → Book.complete q = true

theorem completeLoads (m : Pending) : LoadPages := by
  intro q hq hQ
  by_cases early : q ≤ 8
  · interval_cases q
    · exact Book.load2
    · exact Book.load3
    · exact Book.load4
    · exact Book.load5
    · exact Book.load6
    · exact Book.load7
    · exact Book.load8
  by_cases last : q = 28
  · subst q
    exact Book.load28
  exact m q (by omega) (by omega)

theorem active (four : Digits.RowShape 4) (five : Digits.RowShape 5)
    (m : Pending) : ChainDetailed.Checks Page.Dataset.store :=
  archive four five (completeLoads m) supported_all

theorem activeFits (four : Digits.RowShape 4) (five : Digits.RowShape 5)
    (m : Pending) {lo hi : ℚ}
    (screened : Ledger2754.ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  fits four five (completeLoads m) supported_all screened high pool
#print axioms active
#print axioms activeFits
end Uniform2754.Small.Panel
