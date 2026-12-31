import PrefixCap
import MomentMean
import SeventeenCap
namespace Short2755.Primary.RootGame.Moment
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
def width : ℚ := 78/100
def flexCap : ℚ := 210/1000
def pool : ℚ := 1965/100000
def avg (r : ℚ) := max (base-width) (r*flexCap)
def limit (w : Row) (r : ℚ) :=
 r*pool + shift width (avg r) + (acc*Cap.U w + Cap.F w)*2^127
def risk (w : Row) (r : ℚ) := Alt131.c + limit w r/2^127 - floorQ
def x (w : Row) (r : ℚ) := ((start w).lo:ℚ)*risk w r*(1+2*risk w r)
end
end Short2755.Primary.RootGame.Moment
