import Alias29ColumnKernel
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
abbrev entries (J : Type) [Fintype J] : Fintype (J → Ans) := inferInstance
local instance : Fintype (Sites → Ans) := entries Sites
variable {I : Type} (lower : K → ProbComp I) (plan : I → Column.Top.Plan Sites)
    (reward : I → (Sites → Ans) → Ans → ℚ)
    (nn : ∀ i x y, 0 ≤ reward i x y)

/-- Raw left table and root. No successful selection contributes zero. -/
def selected (i : I) :=
  expectedValue (Counter92.uniform (Sites → Ans)) fun x =>
    match (Column.Top.policy (plan i)).choose (Column.view (Column.map Column.decode x)) with
    | none => 0
    | some _ => expectedValue (Counter92.uniform Ans) fun y => ENNReal.ofReal (reward i x y:ℝ)
def externalSearch := expectedValue (keys >>= lower) (selected plan reward)

include nn in
theorem selected_eq (i : I) :
    selected plan reward i =
      ENNReal.ofReal (Column.realPay (Column.Top.policy (plan i)) (reward i):ℝ) := by
  unfold selected Column.realPay
  rw [←Counter92.uniformMean _ (fun x => by
    split
    · exact le_rfl
    · exact umean_nonneg (nn i x))]
  apply congrArg (expectedValue _)
  funext x
  split
  next e => simp [e]
  rename_i z e
  simp only [e]
  exact Counter92.uniformMean _ (nn i x)

include nn L in
theorem Ledger.externalSearchBound (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (gap exceptional : K → ℝ≥0∞)
    (traces : ∀ k, Charged f u adv q n k
      (Experiment.actual lower plan reward k - gap k - exceptional k))
    (rest : expectedValue keys exceptional ≤ ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ)) :
    externalSearch keys lower plan reward ≤ ENNReal.ofReal ((q*(1/2^127):ℚ):ℝ) := by
  let r := Classical.choice (Counter92.represented (keys >>= lower))
  have z := Experiment.bridge keys lower plan reward nn r
  have b := L.stoppedTop keys f u adv q n r.law (fun i => plan (r.out i))
    (fun i => reward (r.out i)) (fun i => nn (r.out i)) low hi hn laws
    (Experiment.actual lower plan reward) gap exceptional traces rest small (by
      rw [z]
      refine le_trans ?_ (le_add_of_nonneg_left (Rat.cast_nonneg.mpr (CellChoice.Build.padPositive q 0 le_rfl)))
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
#print axioms Ledger.externalSearchBound
end
end Short2755.Primary.RootGame.Alias29.External
