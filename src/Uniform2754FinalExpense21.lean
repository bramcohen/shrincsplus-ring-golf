import Uniform2754FinalPhysicalNet21
import Uniform2754TransportBottomDriverOuterPhysicalExpense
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
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)
variable (amount raw : K → ℝ≥0∞) (b : K → ℚ)


namespace Expense

def available (q : ℕ) : ℚ := (q:ℚ)*roomLeft-charge q

theorem available_floor (q : ℕ) (hi : q ≤ 2^127) :
    (q:ℚ)*(8749/1000*atom + 3/2^272) ≤ available q := by
  have e : roomLeft = 17*atom + 3/2^272 := by decide +kernel
  rw [available,e]
  linarith only [charge_fit q hi]

theorem charge_nonneg (q : ℕ) : 0 ≤ charge q := by
  have r := rates.2.1
  unfold charge atom
  cases q with
  | zero => simp
  | succ q =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    positivity

variable (keys : ProbComp K)

theorem covered (hi : Q-2 ≤ 2^127)
    (staged extra : K → ℝ≥0∞)
    (split : ∀ k ∈ support keys, usable (fail k) →
      ENNReal.ofReal (b k : ℝ) + raw k ≤ staged k + extra k)
    (stage : expectedValue keys staged ≤ ENNReal.ofReal (charge (Q-2) : ℝ))
    (left : expectedValue keys extra ≤ ENNReal.ofReal (available (Q-2) : ℝ)) :
    expectedValue keys (rest fail raw b) ≤
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*roomLeft:ℚ):ℝ) := by
  have room : 0 ≤ available (Q-2) := by
    apply le_trans _ (available_floor _ hi)
    unfold atom
    positivity
  have h : expectedValue keys (rest fail raw b) ≤
      expectedValue keys staged + expectedValue keys extra := by
    rw [←expectedValue_add]
    apply expectedValue_mono_of_support
    intro k hk
    unfold rest
    split
    · exact split k hk (by assumption)
    · exact bot_le
  refine h.trans ((add_le_add stage left).trans ?_)
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (charge_nonneg _)) (Rat.cast_nonneg.mpr room),
      ←Rat.cast_add, available, add_sub_cancel]
end Expense
#print axioms Expense.covered
#print axioms Expense.available_floor
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
