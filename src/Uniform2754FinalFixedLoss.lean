import Uniform2754FinalAveraged
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail Alt131.Bucket


namespace Final2754

/-- UNTESTED. `horizon` with the fixed loss `F` as a parameter, any `F ≤ 2/2^127`. -/
theorem horizon_fixed (F : ℚ) (hF : F ≤ 2/2^127) (Q : ℕ) (h : 3 ≤ Q) :
    F + biasFactor*(Refined.reducedTier*allowanceAt (Q-2) + 1/2^160 +
      ((Q-2:ℕ):ℚ)*perAction) ≤ Q*(1/2^127) := by
  have e := pay_limit (Q-2) (by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ Q)] at e ⊢
  linarith only [e,hF]

variable {K : Type} (keys : ProbComp K) (fail : K → Failures)
    (pay : K → ℝ≥0∞) (Q : ℕ)

/-- UNTESTED. `mixed_horizon` with the fixed loss `F` as a nonnegative parameter, `F ≤ 2/2^127`, in place of `1/2^132`. -/
theorem mixed_horizon_fixed (F : ℚ) (F0 : 0 ≤ F) (hF : F ≤ 2/2^127)
    (low : 3 ≤ Q) (law : Laws keys fail)
    (main : ∀ k, strong (fail k) → pay k ≤ ENNReal.ofReal (allowanceAt (Q-2):ℝ))
    (weak : ∀ k, ¬strong (fail k) → usable (fail k) →
      pay k ≤ ENNReal.ofReal ((3*allowanceAt (Q-2):ℚ):ℝ))
    (bad : ∀ k, ¬usable (fail k) → pay k ≤ 1)
    (actual : ℝ≥0∞)
    (bridge : actual ≤ ENNReal.ofReal (F:ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have a := allowancePos (Q-2)
  have b : 0 ≤ biasFactor := by decide +kernel
  have r : 0 ≤ Refined.reducedTier := by decide +kernel
  have e : 0 ≤ perAction := by decide +kernel
  have Fr : (0:ℝ) ≤ (F:ℝ) := Rat.cast_nonneg.mpr F0
  have t := Refined.blend keys fail law pay _ a main weak bad
  refine bridge.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add t le_rfl) (by exact bot_le))).trans ?_)
  have z := ENNReal.ofReal_le_ofReal (Rat.cast_le (K:=ℝ) |>.mpr (horizon_fixed F hF Q low))
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Rat.cast_nonneg.mpr b),
    ENNReal.ofReal_add (by positivity) (by positivity)] at z
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using z

#print axioms horizon_fixed
#print axioms mixed_horizon_fixed
end Final2754
end
end Short2755.Primary.RootGame.Alias29.External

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

/-- UNTESTED. `underAverage` with the fixed loss `F` as a nonnegative parameter, `F ≤ 2/2^127`, in the `top` premise
in place of `1/2^132`; everything else is as in `underAverage`. -/
theorem underAverage_fixed (F : ℚ) (F0 : 0 ≤ F) (hF : F ≤ 2/2^127)
    {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (law : Laws keys fail) (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal (F:ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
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
  apply mixed_horizon_fixed keys fail p Q F F0 hF low law _ _ _ actual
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
#print axioms underAverage_fixed
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
