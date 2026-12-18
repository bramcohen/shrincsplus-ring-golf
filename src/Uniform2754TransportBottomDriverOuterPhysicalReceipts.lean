import Uniform2754TransportBottomDriverOuterPhysicalPair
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

namespace Slots
variable {K : Type}
local notation "RunAt" => I × (Fin q → _root_.Alias29.Shortage.Ans)
variable (s : Slots K (I × (Fin q → _root_.Alias29.Shortage.Ans)) q)
structure Receipts (amount kept : ℝ≥0∞) where
  prefixData : s.Prefix
  actual : RunAt → ℚ
  clean : RunAt → ℚ
  game : amount ≤ ENNReal.ofReal ((baseline (q:=q) μ).ev actual:ℝ)
  remains : ENNReal.ofReal ((baseline (q:=q) μ).ev clean:ℝ) ≤ kept
  one : Fin q → Fin 7 → RunAt → ℚ
  classified : ∀ j l, Single (baseline (q:=q) μ) (one j l) ∨ Double (baseline (q:=q) μ) (one j l)
  covers : ∀ w, actual w ≤ clean w + ∑ j, ((∑ l, one j l w) + s.fee j w)
theorem transport {amount kept : ℝ≥0∞} (h : s.Receipts μ amount kept) :
    amount ≤ kept + ENNReal.ofReal (charge q:ℝ) := by
  let c (j : Fin q) w := (∑ l, h.one j l w) + s.fee j w
  have price := s.stage_charge μ h.prefixData c h.one h.classified (fun _ _ => le_rfl)
  have b := RootGame.mono (baseline (q:=q) μ) h.covers
  rw [RootGame.add] at b
  have b' := Rat.cast_le (K:=ℝ) |>.mpr (b.trans (add_le_add le_rfl price))
  rw [Rat.cast_add] at b'
  exact h.game.trans (((ENNReal.ofReal_le_ofReal b').trans ENNReal.ofReal_add_le).trans
    (add_le_add h.remains le_rfl))
#print axioms transport
end Slots
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
