import Uniform2754TransportBottomDriverOuterPhysicalKeptExecution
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
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)
namespace Kept

open _root_.Alias29.Contest
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
open Physical
attribute [local irreducible] trial
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
local notation "StepTape" => _root_.Uniform2754.Compiler.Tape (Q-2)

variable (seed : E → Starts → SecretKey) (data : E → Starts → Table → Hash)
    (keep : E → Starts → Table → Rows → Prop)
def award (e : E) (r : Starts) (T : Table) (u : Rows) :=
  _root_.Uniform2754.Compiler.Tape.flag ((v e).wins (seed e r) (fun S => rebuild (data e r S) u) T ∧ keep e r T u)
variable (a : ∀ e r H, Execution p f v e r H)
theorem actual (e : E) (r : Starts) (T : Table) (b : FibTab) (H : DigTab)
    (hs : (a (e,b) r H).sk = seed e r)
    (ho : (a (e,b) r H).oracle = fun U => mergeH (data e r U) b H)
    (hk : (a (e,b) r H).keep = fun U => keep e r U (combined b H)) :
    award v seed data keep e r T (combined b H) = winsAt p f v (supply p f v a) ((e,b),r,H) T := by
  simp only [award,winsAt,supply,Dispatch.keptReward,Dispatch.wins,plan,applied,adapter,unchanged,hs,ho,hk,rebuild_eq]
#print axioms actual
open JointServices.Expense
variable {I K : Type} [Fintype I] (μ : Law I) 
    (s : Slots K (I × (Fin (Q-2) → _root_.Alias29.Shortage.Ans)) (Q-2))
    (amount : ℝ≥0∞) (h : usable f)
def measured
    (hs : ∀ e, ∀ b ∈ support (SF (encoded (f:=f) p e)), ∀ r, ∀ H ∈ support (ST (encoded (f:=f) p e)),
      (a (e,b) r H).sk = seed e r)
    (ho : ∀ e, ∀ b ∈ support (SF (encoded (f:=f) p e)), ∀ r, ∀ H ∈ support (ST (encoded (f:=f) p e)),
      (a (e,b) r H).oracle = fun U => mergeH (data e r U) b H)
    (hk : ∀ e, ∀ b ∈ support (SF (encoded (f:=f) p e)), ∀ r, ∀ H ∈ support (ST (encoded (f:=f) p e)),
      (a (e,b) r H).keep = fun U => keep e r U (combined b H))
    (proof : s.Receipts μ amount (rawAverage ξ (originalScenes (f:=f) p) (award v seed data keep))) :
    Environment ξ p f v (supply p f v a) amount (ENNReal.ofReal (JointServices.Expense.charge (Q-2):ℝ)) 0 h := by
  refine ready ξ p f v μ a s amount h _ ?_ ?_ proof
  · intro e r T u
    unfold award _root_.Uniform2754.Compiler.Tape.flag
    split <;> decide
  intro e r T b hb H hH
  exact (actual p f v seed data keep a e r T b H (hs e b hb r H hH) (ho e b hb r H hH) (hk e b hb r H hH)).le
#print axioms measured


end Kept
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
