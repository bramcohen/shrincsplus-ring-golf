import Alias29ColumnBound
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
section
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
def rotationCost (q : ℕ) := Column.delta * (q*(1/2^127))

theorem roomForRotation (q : ℕ) :
    lossCap q + rotationCost q ≤ (tier-reducedTier)*allowanceAt q := by
  have a : (q:ℚ)*(99/100/2^127) ≤ allowanceAt q := by
    unfold allowanceAt;split
    next h => exact (CellChoice.Prefix.ceilingIff q _).mpr (loadShort q h)
    exact le_rfl
  have t : 223/10^9/2^127 + Column.delta*(1/2^127) ≤
      (tier-reducedTier)*(99/100/2^127) := by decide +kernel
  unfold lossCap rotationCost
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_left a (by decide +kernel : 0 ≤ tier-reducedTier)]

include L in
theorem Ledger.withRotation (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (actual gap : K → ℝ≥0∞)
    (rest : expectedValue keys (fun k => actual k - (billAt f u adv q n k + gap k)) ≤
      ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ)) :
    (expectedValue keys actual).toReal + (rotationCost q:ℝ) ≤
      ((tier*allowanceAt q+1/2^160+1/2^348+residualBudget:ℚ):ℝ) := by
  let z := billAt f u adv q n
  have h := L.mixture keys f u adv q n low hi hn laws
  have b : expectedValue keys actual ≤
      ENNReal.ofReal ((reducedTier*allowanceAt q+1/2^160+1/2^348+lossCap q+residualBudget:ℚ):ℝ) := by
    refine le_trans (b:=expectedValue keys (fun k => z k + gap k + (actual k-(z k+gap k)))) ?_ ?_
    · apply expectedValue_mono
      intro k
      rw [add_comm]
      exact tsub_le_iff_right.mp le_rfl
    rw [expectedValue_add,expectedValue_add]
    refine (add_le_add (add_le_add h small) rest).trans ?_
    have a0 := allowancePos q
    have p : 0 ≤ reducedTier := by decide +kernel
    have r : 0 ≤ residualBudget := by decide +kernel
    have s : 0 ≤ lossCap q := by unfold lossCap; positivity
    rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr s),
      ←Rat.cast_add,←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr r),
      ←Rat.cast_add]
  have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  have a0 := allowancePos q
  have p : 0 ≤ reducedTier := by decide +kernel
  have r : 0 ≤ residualBudget := by decide +kernel
  have s : 0 ≤ lossCap q := by unfold lossCap; positivity
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (by positivity))] at e
  refine (add_le_add e le_rfl).trans ?_
  rw [←Rat.cast_add]
  exact (Rat.cast_le (K:=ℝ)).mpr (by linarith only [roomForRotation q])

#print axioms Ledger.withRotation
end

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
