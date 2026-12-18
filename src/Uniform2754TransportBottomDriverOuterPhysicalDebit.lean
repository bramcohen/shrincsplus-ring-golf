import Uniform2754TransportBottomDriverOuterPhysicalComparison
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)



variable (amount gap raw : K → ℝ≥0∞) (b : K → ℚ)

def roomLeft : ℚ := 17*(1/2^128)^2 + 3/2^272
def rest (k : K) := if usable (fail k) then ENNReal.ofReal (b k : ℝ) + raw k else 0
def used (k : K) := ENNReal.ofReal ((((Q-2:ℕ):ℚ)*(1/2^272):ℚ):ℝ) + rest fail raw b k
theorem debit_ok (k : K) (h : usable (fail k)) :
    ENNReal.ofReal (Fresh.retryShare Q (b k) : ℝ) + raw k ≤ used fail Q raw b k := by
  rw [used,rest,if_pos h,←add_assoc,Fresh.retryShare,Rat.cast_add]
  exact add_le_add ENNReal.ofReal_add_le le_rfl
theorem total_ok (keys : ProbComp K)
    (budget : expectedValue keys (rest fail raw b) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*roomLeft:ℚ):ℝ)) :
    expectedValue keys (used fail Q raw b) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
  unfold used
  rw [expectedValue_add,expectedValue_const (by simp)]
  refine (add_le_add le_rfl budget).trans ?_
  have t : perAction = 1/2^272 + roomLeft := by unfold perAction roomLeft; ring
  rw [←Rat.cast_mul,t,mul_add,Rat.cast_add,ENNReal.ofReal_add]
  · positivity
  · unfold roomLeft; positivity
#print axioms debit_ok
#print axioms total_ok

end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
