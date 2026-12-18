import Alias29ColumnTight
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
theorem payRotation (q : ℕ) :
    rotationCost q ≤ Primary.allowance * (biasFactor * rotationCost q) := by
  have p : 0 ≤ rotationCost q := by unfold rotationCost Column.delta; positivity
  rw [←mul_assoc]
  exact le_mul_of_one_le_left p (by decide +kernel)
include L in
theorem Ledger.raw {J I : Type} [Fintype J] [Fintype I] (sites : Fintype.card J ≤ 21549)
    (α : Law I) (p : I → Column.Policy J) (reward : I → (J → Ans) → Ans → ℚ)
    (nonneg : ∀ i x y, 0 ≤ reward i x y)
    (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (actual gap : K → ℝ≥0∞)
    (rest : expectedValue keys (fun k => actual k - (billAt f u adv q n k + gap k)) ≤
      ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ))
    (bridge : (Column.rectangleAvg α p reward : ℝ) ≤
      (CellChoice.Build.padded q 0:ℝ) + (biasFactor:ℝ)*(expectedValue keys actual).toReal) :
    Column.originalAvg α p reward ≤ q*(1/2^127) := by
  have h := L.withRotation keys f u adv q n low hi hn laws actual gap rest small
  apply Column.finish α p reward nonneg sites (by positivity)
  apply le_trans _ (tierPad q low)
  change Primary.allowance * _ + rotationCost q ≤ _
  refine (add_le_add le_rfl (payRotation q)).trans ?_
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add,Rat.cast_mul]
  refine (add_le_add bridge le_rfl).trans ?_
  rw [add_assoc,←mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ biasFactor)))
#print axioms Ledger.raw
end
end Short2755.Primary.RootGame.Alias29.External
