import Uniform2754ReplayThree
import Uniform2754ReplayLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
open Contacts Batch Draw2754
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000

theorem threePooled (s : Policy.SizeBundle 19) (v : Policy.rowOK 18)
    {lo hi : ℚ} (h : Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731) :
    adjustedRegular + heavyCost + (560208385/10^5-151/138*(lo+hi)) ≤ Draw2754.cap := by
  have e := replayPooled (direct:=1385175886/10^5) (Policy.threeOK s v) Policy.threePrice.1 h low high
  linarith only [e]

theorem threeThreshold (s : Policy.SizeBundle 19) (v : Policy.rowOK 18)
    {lo hi : ℚ} (h : Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731) (pool : lo+hi ≤ 5119) :
    adjustedRegular + heavyCost + 7/10 ≤ Draw2754.cap := by
  have e := threePooled s v h low high
  linarith only [e,pool]

#print axioms threePooled
#print axioms threeThreshold
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
