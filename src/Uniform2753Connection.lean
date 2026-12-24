import Uniform2753Forest
import Uniform2754FinalAveraged
import Uniform2754SmallPanelComplete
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


open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Experiment
theorem via2753 {D : Finset Query} {lower : K → ProbComp (Seed D)}
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (forest : Uniform2753.Bridge.SplitForest g)
    {lo hiBill : ℚ} (screened : ClosedHigh.Screened lo hiBill)
    (large : hiBill ≤ 273258277/10^5) (pool : lo+hiBill ≤ 62378397285/10^7)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  obtain ⟨room,fit,ok⟩ := Uniform2754.Small.Panel.allPagesFit screened large pool
  exact underAverage keys fail coin v adv n Q amount gap actual fit ok low hi hn
    (Uniform2753.Bridge.mixedLaws prior fail g eq forest) c loss top
#print axioms via2753
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
