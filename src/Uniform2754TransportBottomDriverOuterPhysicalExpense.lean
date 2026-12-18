import Alias29ColumnStage
import Uniform2754TransportBottomDriverOuterPhysicalDebit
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
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)

namespace Expense
variable {I : Type} [Fintype I] (μ : Law I) {q : ℕ}
open Stopped
def atom : ℚ := 1/2^256

theorem rates : leafRate ≤ rootRate ∧ 0 ≤ rootRate ∧ (2^127:ℚ)*rootRate ≤ 2501/1000 := by
  unfold leafRate rootRate Column.Root
  rw [Fintype.card_fin]
  decide +kernel
def charge (q : ℕ) := ((q:ℚ)*7 + (q:ℚ)*((q:ℚ)-1)/2*rootRate)*atom
theorem charge_fit (q : ℕ) (hi : q ≤ 2^127) :
    charge q ≤ (q:ℚ)*(8251/1000)*atom := by
  have qhi : (q:ℚ) ≤ 2^127 := by exact_mod_cast hi
  have h := (mul_le_mul_of_nonneg_right qhi rates.2.1).trans rates.2.2
  unfold charge
  apply mul_le_mul_of_nonneg_right _ (by unfold atom; positivity)
  have ok : (7:ℚ) + ((q:ℚ)-1)/2*rootRate ≤ 8251/1000 := by linarith only [h,rates.2.1]
  convert mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg (α:=ℚ) q) using 1
  ring
theorem evsum {A : Type} [Fintype A] (v : A → I → ℚ) :
    μ.ev (fun i => ∑ a, v a i) = ∑ a, μ.ev (v a) := by
  simp only [Law.ev,mul_sum]
  exact sum_comm
theorem prior_sum (q : ℕ) :
    (∑ t : Fin q, (t.val:ℚ)) = (q:ℚ)*((q:ℚ)-1)/2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring
#print axioms rates
#print axioms charge_fit
#print axioms prior_sum
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
