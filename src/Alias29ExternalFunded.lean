import Alias29ExternalTotal
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
variable {K : Type} (keys : ProbComp K) (f : K → Failures) (u : K → Key)
    (adv : K → Adv Salt Msg Answer) (q n : ℕ)
open Refined (reducedTier)
open Alt131.Bucket
include L in
theorem Ledger.funded (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (actual gap : K → ℝ≥0∞)
    (rest : expectedValue keys (fun k => actual k - (billAt f u adv q n k + gap k)) ≤
      ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ)) :
    expectedValue keys actual ≤
      ENNReal.ofReal ((tier*allowanceAt q+1/2^160+1/2^348+residualBudget:ℚ):ℝ) := by
  let z := billAt f u adv q n
  have e := lossCombine keys q actual z gap rest small
  have h := L.mixture keys f u adv q n low hi hn laws
  refine le_trans (b:=expectedValue keys (fun k => z k + (actual k-z k))) ?_ ?_
  · apply expectedValue_mono
    intro k
    rw [add_comm]
    exact tsub_le_iff_right.mp le_rfl
  rw [expectedValue_add]
  refine (add_le_add h e).trans ?_
  have p := allowancePos q
  have m : 0 ≤ reducedTier := by decide +kernel
  have r : 0 ≤ extraRoom q := add_nonneg
    (by decide +kernel) (mul_nonneg (by decide +kernel) p)
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr r),←Rat.cast_add]
  exact le_of_eq (by unfold extraRoom; congr 2; ring)

include L in
theorem Ledger.comparison (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (actual gap : K → ℝ≥0∞)
    (rest : expectedValue keys (fun k => actual k - (billAt f u adv q n k + gap k)) ≤
      ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ))
    {I : Type} [Fintype I] (α : Law I) (obs : I → ℕ) (payoff : I → ℕ → Fin 5 → ℚ)
    (nn : ∀ i v j, 0 ≤ payoff i v j)
    (bridge : (α.ev (fun i => rectangle (payoff i)):ℝ) ≤
      (CellChoice.Build.padded q 0:ℝ) + (biasFactor:ℝ)*(expectedValue keys actual).toReal) :
    α.ev (fun i => uniform (obs i) (payoff i)) ≤ q*(1/2^127) := by
  have h := L.funded keys f u adv q n low hi hn laws actual gap rest small
  have a0 := allowancePos q
  have t : 0 ≤ tier := by decide +kernel
  have d0 : 0 ≤ residualBudget := by decide +kernel
  have b : (expectedValue keys actual).toReal ≤
      ((tier*allowanceAt q+1/2^160+1/2^348+residualBudget:ℚ):ℝ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (by positivity)))
  apply (columnCost α obs payoff nn).trans
  apply le_trans _ (tierPad q low)
  apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
  apply (Rat.cast_le (K:=ℝ)).mp
  apply bridge.trans
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left b
    (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ biasFactor)))).trans_eq ?_
  rw [←Rat.cast_mul,←Rat.cast_add]
#print axioms Ledger.comparison
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004
