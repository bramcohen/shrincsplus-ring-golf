import Alias29ColumnKeyLaws
import Uniform2754FinalPostedMixed
import Uniform2754FinalRoutes
import Uniform2754FinalSmall
import Uniform2754FinalTransfer
import Uniform2754FinalUsable
import Uniform2754OrdinaryHistoryProbeLedger
import Uniform2754FinalSchedule
import Uniform2754FinalFixedCost
import Uniform2754FinalPostedCap
import Uniform2754FinalPoint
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

def mainCost (k : K) (h : strong (fail k)) (L : ℕ) (w : Row) :=
  (coin k).ev fun i => quote (Q-2) (postedMasked (v k i) (fail k) h).game (adv k i) L w

def rareCost (k : K) (h : usable (fail k)) (w : Row) :=
  (coin k).ev fun i =>
    quote (Q-2) (Wide.Scan2754.game (Wide.data h) (v k i)) (adv k i) (2^40) w +
      (1-(Wide.Scan2754.tries h (v k i).t)^(n k i))

structure Comparison : Prop where
  main : ∀ L, Stopped.permitted (Q-2) L → ∀ w k (h : strong (fail k)),
    amount k ≤ ENNReal.ofReal (mainCost fail coin v adv Q k h L w:ℝ) + gap k
  rare : ∀ w k, ¬strong (fail k) → ∀ h : usable (fail k),
    amount k ≤ ENNReal.ofReal (rareCost fail coin v adv n Q k h w:ℝ) + gap k
  other : ∀ k, ¬usable (fail k) → amount k ≤ 1

theorem underAverage {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (law : Laws keys fail) (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  let p := fun k => amount k - gap k
  have b : expectedValue keys amount ≤ expectedValue keys p +
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
    refine le_trans ?_ (add_le_add le_rfl loss)
    rw [←expectedValue_add]
    exact expectedValue_mono keys (fun _ => tsub_le_iff_right.mp le_rfl)
  obtain ⟨L,w,hw,m⟩ := strongSchedule fit ok (Q-2) (by omega) hi
  obtain ⟨z,r⟩ := weakSchedule fit ok (Q-2) (by omega) hi
  apply mixed_horizon keys fail p Q low law _ _ _ actual
    (top.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b bot_le)))
  · intro k h
    refine (tsub_le_iff_right.mpr (c.main L hw w k h)).trans
      (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
    exact (RootGame.mono (coin k) (fun i => m (postedMasked (v k i) (fail k) h) (adv k i))).trans_eq
      (RootGame.const _ _)
  · intro k s h
    refine (tsub_le_iff_right.mpr (c.rare z k s h)).trans
      (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
    exact (RootGame.mono (coin k) (fun i => r h (v k i) (adv k i) (n k i) (hn k i))).trans_eq
      (RootGame.const _ _)
  · intro k h
    exact tsub_le_self.trans (c.other k h)
#print axioms underAverage
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
