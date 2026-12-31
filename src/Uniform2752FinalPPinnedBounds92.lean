import Uniform2752FinalPPinnedBounds
import Uniform2752FinalPWindow
import Uniform2752FinalPAverage
import Uniform2754FinalClean
import Uniform2754FinalPCases
import Uniform2752FinalPWeak
import Uniform2754FinalOuter
import Uniform2754FinalWeak
import Tight
import Uniform2754FinalPPay
import Uniform2754FinalPReg
import Uniform2752FinalPScan
import Uniform2754FinalPSetOmit
import Uniform2754FinalPSetFlags
import Uniform2752FinalPInterval
import Uniform2752FinalPWitnessPinned
import Uniform2752FinalPFromDrawsOffsetA
import Uniform2754HeaderPWindows
import Uniform2754DrawPrice
import Alias29Moment
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29HighReplay
import Alias29ExternalFees
import Uniform2752FinalPFundedOffset
import Uniform2752FinalPTopOffsetAdd
import Uniform2752FinalPFundedOffPoint
import Uniform2752FinalPHeaderWindows
import Uniform2752FinalPMeanCap
import Uniform2752FinalPPoint2752
import Uniform2752FinalPFundedOffPoint36
import Uniform2752FinalPLedgerPoint2752
import Alias29ContactsBill
import Uniform2754Tail
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open scoped Classical
noncomputable section
theorem high_point2752_92 {dd : ℚ}
  (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6) :
  Draw2754P.ratio point2752 * (actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6 := by
 have h := mul_le_mul_of_nonneg_left
  (show actualHeavy.pooledCost + 2/10^16 ≤ largeBill coreHeavy + 92/10^6 + 2/10^16 by
    linarith [Tail2754.reducedHeavy]) ratio_point2752_nonneg
 exact h.trans hh
#print axioms high_point2752_92
end
end Short2755.Primary.RootGame.Alias29.Reentry
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint
variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
