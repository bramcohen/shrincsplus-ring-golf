import Uniform2754Remaining
set_option autoImplicit false

/-- `screenedFits` with the low cap 5000: `flexible` needs only
    `277 + 151/138*lo - 3089 <= 332225862/10^5`, i.e. `lo <= 5606.14`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
open Contacts Batch Uniform2754.PairedLow Uniform2754.PairedHigh Draw2754
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

theorem screenedFitsWide {lo hi : ℚ} (h : Screened lo hi) (low : lo ≤ 5000) (high : hi ≤ 2731) :
    Fits (140833386/10^5-(277+(151/138*lo-3089)+(151/138*hi-1136)+23)) := by
  apply flexible
  · have t := screenedPrices h
    rw [show (2510:ℚ)+277=2787 by norm_num,show 3089+(151/138*lo-3089)=151/138*lo by ring,show 1136+(151/138*hi-1136)=151/138*hi by ring,
      show (86:ℚ)+23=109 by norm_num]
    exact t
  · linarith only [low]
  · linarith only [high]

#print axioms screenedFitsWide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
