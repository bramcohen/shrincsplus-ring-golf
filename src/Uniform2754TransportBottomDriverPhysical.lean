import Uniform2754TransportBottomDriverModel
import Uniform2754FinalAveraged
import Uniform2754Menu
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
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)


open _root_.Uniform2754.Compiler.Tape (Model)

variable {I : Type} [Fintype I] (μ : K → Law I) (b : K → I → _root_.Uniform2754.Compiler.Tape.Model Q)

def tableCost (k : K) := (μ k).ev fun i => (b k i).amount
def baselineCost (k : K) := (μ k).ev fun i => (b k i).charge

theorem table_bound (k : K) :
    tableCost Q μ b k ≤ baselineCost Q μ b k :=
  RootGame.mono (μ k) (fun i => (b k i).under)

omit [Fintype Msg] in
theorem comparison_of_physical
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (tableCost Q μ b k : ℝ) + gap k)
    (main : ∀ L, Stopped.permitted (Q-2) L → ∀ w k (h : strong (fail k)),
      baselineCost Q μ b k ≤ mainCost fail coin v adv Q k h L w)
    (rare : ∀ w k, ¬strong (fail k) → ∀ h : usable (fail k),
      baselineCost Q μ b k ≤ rareCost fail coin v adv n Q k h w)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail coin v adv n Q amount gap := by
  have pass (k : K) (x : ℚ) (h : baselineCost Q μ b k ≤ x) :
      amount k ≤ ENNReal.ofReal (x:ℝ) + gap k :=
    (decomp k).trans (add_le_add (ENNReal.ofReal_le_ofReal
      (Rat.cast_le.mpr ((table_bound Q μ b k).trans h))) le_rfl)
  exact ⟨fun L hl w k h => pass k _ (main L hl w k h),
    fun w k ns h => pass k _ (rare w k ns h),other⟩

#print axioms comparison_of_physical
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
