import Uniform2754FinalAveraged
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

open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
theorem fundedAverage {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {bound x y deep : ℚ} (route : Final2754.Route bound)
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (retained : tableCost (Ordinary2754.keptLayers (Ordinary2754.timedComputed guide) 26) ≤ x/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    (paired : Uniform2754.PairedLow.RaisedChecks)
    (oc : x+y+123/1000 ≤ 4980) (dc : deep ≤ 2731)
    (pool : x+y+123/1000+deep ≤ bound)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  obtain ⟨_,fit,ok⟩ := route.funded
    ⟨paired,Ordinary2754.Triple.ledger26 guide ledger retained others,high⟩ oc dc pool
  exact underAverage keys fail coin v adv n Q amount gap actual fit ok low hi hn
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) c loss top

theorem allBudgets (unit : actual ≤ 1) (floor : Q < 3 → actual = 0)
    (inside : 3 ≤ Q → Q < 2^127 →
      actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  by_cases low : 3 ≤ Q
  · by_cases hi : Q < 2^127
    · exact inside low hi
    · refine unit.trans ?_
      have h : (2:ℚ)^127 ≤ Q := by exact_mod_cast le_of_not_gt hi
      have x : (1:ℚ) ≤ Q*(1/2^127:ℚ) := by linarith
      simpa using ENNReal.ofReal_le_ofReal (Rat.cast_le (K:=ℝ) |>.mpr x)
  · rw [floor (by omega)]
    exact bot_le
#print axioms fundedAverage
#print axioms allBudgets
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
