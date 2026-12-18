import Alias29ColumnLift
import Alias29ColumnTop
import Alias29ColumnStrong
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
structure Charged (k : K) (amount : ℝ≥0∞) where
  bounded : amount ≤ 1
  main : ∀ h : strong (f k), ∀ m, Stopped.permitted q m → ∀ w : Row,
    Stopped.Comparison (strongKey (u k) (f k) h).model.game (adv k) q m w
      (amount - extraRetry (u k) n (f k))
  rare : ¬strong (f k) → ∀ h : usable (f k), ∀ m, Stopped.permitted q m → ∀ w : Row,
    Stopped.Comparison (Wide.game (Wide.data h) (u k)) (adv k) q m w
      (amount - ENNReal.ofReal ((1-(Wide.tries h (u k).t)^n : ℚ):ℝ))

theorem Charged.paid {k : K} {amount : ℝ≥0∞} (p : Charged f u adv q n k amount) :
    amount ≤ postedBillAt f u adv q n k := by
  rw [postedBillAt,postedConditionalPay]
  split
  next h =>
    apply (tsub_le_iff_right).mp
    exact Stopped.compare _ _ _ (p.main h)
  next no =>
    refine le_trans ?_ le_self_add
    split
    next h =>
      apply (tsub_le_iff_right).mp
      exact Stopped.compare _ _ _ (p.rare no h)
    · exact p.bounded

abbrev Sites := Fin 21549
include L in
theorem Ledger.stoppedTop {I : Type} [Fintype I]
    (α : Law I) (plan : I → Column.Top.Plan Sites)
    (reward : I → (Sites → Ans) → Ans → ℚ)
    (nonneg : ∀ i x y, 0 ≤ reward i x y)
    (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) (actual gap exceptional : K → ℝ≥0∞)
    (traces : ∀ k, Charged f u adv q n k (actual k - gap k - exceptional k))
    (rest : expectedValue keys exceptional ≤ ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ))
    (bridge : (Column.rectangleAvg α (fun i => Column.Top.policy (plan i)) reward : ℝ) ≤
      (CellChoice.Build.padded q 0:ℝ) + (biasFactor:ℝ)*(expectedValue keys actual).toReal) :
    Column.originalAvg α (fun i => Column.Top.policy (plan i)) reward ≤ q*(1/2^127) := by
  refine L.postedRaw keys f u adv q n (Fintype.card_fin 21549).le α _ reward nonneg
    low hi hn laws actual gap ?_ small bridge
  refine le_trans (expectedValue_mono keys ?_) rest
  intro k
  rw [tsub_le_iff_right]
  have a := (tsub_le_iff_right).mp ((traces k).paid f u adv q n)
  rw [add_comm (postedBillAt _ _ _ _ _ k)] at a
  exact ((tsub_le_iff_right).mp a).trans_eq (add_assoc _ _ _)
#print axioms Ledger.stoppedTop
end
end Short2755.Primary.RootGame.Alias29.External
