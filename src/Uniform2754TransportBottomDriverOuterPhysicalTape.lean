import Uniform2754TransportBottomDriverOuterPhysicalEndpoint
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
theorem lift (t : Fin q) :
    fresh (together μ (counting (Fin q → Ans))) (fun w y => (w.1,Function.update w.2 t y)) := by
  intro f
  rw [together_ev,together_ev]
  exact congrArg μ.ev (funext fun i => fixed_average t (fun w => f (i,w)))
namespace Slots
variable {K : Type}
local notation "DrawRun" => I × (Fin q → Ans)
def same (t : Fin q) (u v : DrawRun) := u.1 = v.1 ∧ ∀ a < t, u.2 a = v.2 a
variable (s : Slots K (I × (Fin q → Ans)) q)
structure Prefix : Prop where
  known : ∀ t u v, same t u v → s.finalAt t u = s.finalAt t v ∧
    s.input t u = s.input t v ∧ s.target t u = s.target t v
  step : ∀ t u v, same t u v → u.2 t = v.2 t → s.middle t u = s.middle t v
  read : ∀ t w, s.read t w = w.2 t
def put (t : Fin q) (w : DrawRun) (y : Ans) : DrawRun := (w.1, Function.update w.2 t y)
theorem earlier (a t : Fin q) (w : DrawRun) (y : Ans) (h : a ≤ t) : same a (put t w y) w := by
  exact ⟨rfl,fun k lt => Function.update_of_ne (lt.trans_le h).ne _ _⟩
theorem predicted (h : s.Prefix) : s.Predicts put where
  last a t w y le := (h.known a _ _ (earlier a t w y le)).1
  goal a t w y le := (h.known a _ _ (earlier a t w y le)).2.2
  middle a t w y lt := h.step _ _ _ (earlier a t w y lt.le) (Function.update_of_ne lt.ne _ _)
  input a t w y lt := (h.known a _ _ (earlier a t w y lt.le)).2.1
  before a t w y lt := by rw [h.read,h.read]; exact Function.update_of_ne lt.ne _ _
  now a w y := by rw [h.read]; exact Function.update_self _ _ _
#print axioms predicted
end Slots
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
