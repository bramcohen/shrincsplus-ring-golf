import Uniform2754SmallPanelComplete
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29
open Reentry
set_option autoImplicit false

/-- The pooled certificate: for any screened pair of prices `lo hi` with `hi ≤ 273258277/10^5` and
`lo + hi ≤ 62378397285/10^7`, a room with `Fits room` and `0 ≤ room + gain` exists. Its data modules
reach `Uniform2754SmallPanelComplete`.
The hypothesis `fit` of the funded-messages theorems is supplied by either wrapper (`fit_route21`, `fit_pooled`); the pooled wrapper is the one the current price figures need (4977.434813 + 1012.982 = 5990.416813 exceeds the route21 pool 5765.18678 and fits the pooled bound 6237.8397285), so `fit_pooled` is the live one. -/
theorem fit_pooled {lo hi : ℚ} (screened : Reentry.Ledger2754.ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7) :
    ∃ room : ℚ, Reentry.Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  obtain ⟨room, fit, ok⟩ := allPagesFit screened high pool
  exact ⟨room, fit, ok⟩
#print axioms fit_pooled
end Uniform2754.Small.Panel
