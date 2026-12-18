import Uniform2754TransportBottomDriverOuterPhysicalTape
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

open _root_.Alias29.Shortage (Ans)
open _root_.Uniform2754.Compiler.Tape.Outer (together together_ev counting)
def Double (m : I → ℚ) := ∃ r b : I → Ans → I, fresh μ r ∧ fresh μ b ∧
    ∀ i, ∃ x y, ∀ u v, m (b (r i u) v) ≤ 1 ∧
      (0 < m (b (r i u) v) → endpoint u = x ∧ endpoint v = y)
theorem pair_price (m : I → ℚ) (h : Double μ m) : μ.ev m ≤ atom := by
  obtain ⟨r,b,a,c,d⟩ := h
  rw [c m,a]
  refine (RootGame.mono μ ?_).trans_eq (RootGame.const μ atom)
  intro i
  obtain ⟨x,y,g⟩ := d i
  exact pair_hit _ x y g
namespace Slots
variable {K : Type}
local notation "DrawRun" => I × (Fin q → Ans)
variable (s : Slots K (I × (Fin q → Ans)) q)
def baseline {q : ℕ} := together μ (counting (Fin q → Ans))
theorem stage_charge (h : s.Prefix) (c : Fin q → DrawRun → ℚ)
    (one : Fin q → Fin 7 → DrawRun → ℚ)
    (fixed : ∀ j l, Single (baseline (q:=q) μ) (one j l) ∨ Double (baseline (q:=q) μ) (one j l))
    (cover : ∀ j w, c j w ≤ (∑ l, one j l w) + s.fee j w) :
    (baseline (q:=q) μ).ev (fun w => ∑ j, c j w) ≤ charge q := by
  refine s.charge_all _ c _ (s.predicted h) (lift μ) one ?_ cover
  intro j l
  rcases fixed j l with b|b
  · exact single_price _ _ b
  exact pair_price _ _ b
#print axioms stage_charge
end Slots
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
