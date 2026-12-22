import Alias29ColumnGame

/-! UNTESTED. `Ledger.externalSearchBound` with an arbitrary target in place of the actual experiment.

`Ledger.stoppedTop` takes any `actual`. Here the charged quantity is a function `target` of the key with `EV actual <= EV target` and `EV target` finite; the bridge then gives the
rectangle average at most the padded term plus the bias factor times `(EV target).toReal`, by `toReal_mono`. The `Charged` premise is stated for `target`, nothing else changes. -/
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
open _root_.Alias29.Shortage (Ans)
open ShrincsGolfCandidate.CodeW
local instance : Fintype (Sites → Ans) := entries Sites
variable {I : Type} (lower : K → ProbComp I) (plan : I → Column.Top.Plan Sites)
    (reward : I → (Sites → Ans) → Ans → ℚ)
    (nn : ∀ i x y, 0 ≤ reward i x y)

include nn L in
theorem Ledger.externalSearchBound_target (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (target gap exceptional : K → ℝ≥0∞)
    (hfin : expectedValue keys target ≠ ⊤)
    (traces : ∀ k, Charged f u adv q n k (target k - gap k - exceptional k))
    (rest : expectedValue keys exceptional ≤ ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ))
    (actual_le : expectedValue keys (Experiment.actual lower plan reward) ≤ expectedValue keys target) :
    externalSearch keys lower plan reward ≤ ENNReal.ofReal ((q*(1/2^127):ℚ):ℝ) := by
  let r := Classical.choice (Counter92.represented (keys >>= lower))
  have z := Experiment.bridge keys lower plan reward nn r
  have b := L.stoppedTop keys f u adv q n r.law (fun i => plan (r.out i))
    (fun i => reward (r.out i)) (fun i => nn (r.out i)) low hi hn laws
    target gap exceptional traces rest small (by
      rw [z]
      refine le_trans ?_ (le_add_of_nonneg_left (Rat.cast_nonneg.mpr (CellChoice.Build.padPositive q 0 le_rfl)))
      refine le_trans (ENNReal.toReal_mono hfin actual_le) ?_
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg
        (by exact_mod_cast (by decide +kernel : 1 ≤ biasFactor)))
  have pos (i : I) : 0 ≤ Column.realPay (Column.Top.policy (plan i)) (reward i) := by
    apply umean_nonneg
    intro x
    split
    · exact le_rfl
    · exact umean_nonneg (nn i x)
  have eq := r.lift (fun i => Column.realPay (Column.Top.policy (plan i)) (reward i)) pos
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr b))
  refine le_trans ?_ eq.ge
  apply expectedValue_mono
  exact fun i => (selected_eq plan reward nn i).le

#print axioms Ledger.externalSearchBound_target
end
end Short2755.Primary.RootGame.Alias29.External
