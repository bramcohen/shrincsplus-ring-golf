import Uniform2754FinalTransfer
import Uniform2754OrdinaryHistoryProbeLedger
import Alias29ColumnKeyLaws
import Uniform2754FinalPostedMixed
import Uniform2754FinalConditional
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
open Final2754 Reentry.Ledger2754.ClosedHigh Contacts
variable {Msg K : Type} [Fintype Msg] [DecidableEq Msg]
  (keys : ProbComp K) (fail : K → Failures) (u : K → Input) (adv : K → Adv Salt Msg Answer)
  (Q : ℕ) (n : K → ℕ) (actual : ℝ≥0∞)

local notation "P" => postedPaid fail u adv Q n

variable (amount gap : K → ℝ≥0∞)
open _root_.Alias29.Shortage.Keys
open Experiment ShrincsGolf
theorem forestBound {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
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
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k, n k ≤ 2^41)
    (c : ∀ k, Compared fail u adv Q n amount gap k)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  refine postedFundedGame keys fail u adv Q n actual route guide retained
    ((Ordinary2754.Triple.restLedger ledger).trans others) high paired oc dc pool low hi hn
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) ?_
  exact top.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (averaged keys fail u adv Q n amount gap c loss) bot_le))
#print axioms forestBound
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
