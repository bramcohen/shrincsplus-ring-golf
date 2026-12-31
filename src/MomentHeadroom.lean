import MomentGrid
namespace Short2755.Primary.RootGame.Moment.Headroom
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
def extra : ℚ := 40/10^6
def room (w : Row) (r : ℚ) := Moment.limit w r + r*extra
theorem exactRoom (w : Row) (r : ℚ) :
  room w r = r*(1969/100000) + shift width (avg r) + (acc*Cap.U w + Cap.F w)*2^127 := by
 unfold room Moment.limit extra Moment.pool
 ring
end
end Short2755.Primary.RootGame.Moment.Headroom
