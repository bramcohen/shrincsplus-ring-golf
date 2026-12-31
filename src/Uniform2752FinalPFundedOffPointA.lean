import Uniform2752FinalPFundedOffset
import Uniform2752FinalPPoint2752
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
def cutoff5713 : ℚ := 5713/4002 * Moment.width
theorem ratio_point2752 : Alias29.Draw2754P.ratio point2752 = 5713/4002 := by
 unfold Alias29.Draw2754P.ratio
 rw [point2752_K]
 norm_num
theorem cutoff_point2752 : Alias29.Draw2754P.cutoff point2752 = cutoff5713 := by
 unfold Alias29.Draw2754P.cutoff cutoff5713
 rw [ratio_point2752]
#print axioms ratio_point2752
#print axioms cutoff_point2752
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
