import Uniform2752FinalPAveraged
import Alias29ColumnStopped
import Uniform2752FinalPWindow
import Uniform2752FinalPMarks
import Uniform2752FinalPAverage
import Uniform2752FinalPMeanCap
import Uniform2752FinalPInterval
import Uniform2754FinalPStrong
import Alias29ExternalLedger
import Uniform2752FinalPRowTape
import Uniform2754FinalPReplay
import Uniform2754FinalPLocal
import Uniform2752FinalPWitnessPinned
set_option autoImplicit false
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
open Final2754P.Interval
theorem splitBill_eq_mainCost {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
  (ν : Law K) (g : K → Game Answer) (adv : K → Adv Salt Msg Answer) (q L : ℕ) (w : Row) :
  Stopped.splitBill ν g adv q L w = ν.ev (fun j => Strong2754P.quote q (g j) (adv j) L w) := by
 rw [Stopped.splitBill, law, jointLaw.ev]
 rfl
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
 (P : _root_.Alias29.U2754.DigestP.Point)
 (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
 (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
 (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)
theorem unit_of_comparison (c : Comparison P fail coin v adv n Q amount gap) :
  ∀ k, ¬usable (fail k) → amount k - gap k ≤ 1 :=
 fun k h => tsub_le_self.trans (c.other k h)
theorem bridge_of_top
  (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
  (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
    expectedValue keys amount) :
  actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
   (expectedValue keys (fun k => amount k - gap k) +
     ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ)) := by
 have b' : expectedValue keys amount ≤ expectedValue keys (fun k => amount k - gap k) +
   ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
  refine le_trans ?_ (add_le_add le_rfl loss)
  rw [←expectedValue_add]
  exact expectedValue_mono keys (fun _ => tsub_le_iff_right.mp le_rfl)
 exact top.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b' bot_le))
#print axioms splitBill_eq_mainCost
#print axioms unit_of_comparison
#print axioms bridge_of_top
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
