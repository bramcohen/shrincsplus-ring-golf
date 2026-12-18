import Uniform2754TransportBottomDriverOuterPhysicalReadyLaw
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

open _root_.Alias29.Contest
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
open Physical
attribute [local irreducible] trial
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
local notation "StepTape" => _root_.Uniform2754.Compiler.Tape (Q-2)

variable (seed : E → Starts → SecretKey) (data : E → Starts → Table → Hash)
def rebuild (base : Hash) (u : Rows) : Hash := mergeH base (fill u) (fun _ => none)
theorem rebuild_general (read : Query → Option (Salt × Message)) (base : Hash) (b : FibTab) (H : DigTab) :
    overlay read base (fill (combined b H)) (fun _ => none) = overlay read base b H := by
  funext k
  unfold overlay
  cases eq : read k with
  | none => rfl
  | some j => obtain ⟨r,m⟩ := j; rfl
theorem rebuild_eq (base : Hash) (b : FibTab) (H : DigTab) :
    rebuild base (combined b H) = mergeH base b H := rebuild_general frame base b H
def exactWin (e : E) (r : Starts) (T : Table) (u : Rows) :=
  (v e).reward (seed e r) (fun S => rebuild (data e r S) u) T
variable (a : ∀ e r H, Execution p f v e r H)
theorem unchanged (z : Network) (g : _root_.Uniform2754.Compiler.History z.sz → Query →
    Option _root_.Alias29.Digest.Answer → BitVec 256) (Q : ℕ) (sk : SecretKey)
    (oracle : Table → Hash) (T : Table) :
    (z.substitute g).success Q sk oracle T = z.success Q sk oracle T := by
  simp only [Network.success,Network.substitute]
theorem attached_win (z : Dispatch Q) (sk : SecretKey) (oracle : Table → Hash) (T : Table) (b : FibTab) :
    (plugged z b).reward sk oracle T = z.reward sk oracle T := by
  simp only [Dispatch.reward,Dispatch.wins,applied,adapter,unchanged]
theorem same_exec (e : E) (r : Starts) (T : Table) (b : FibTab) (H : DigTab)
    (hs : (a (e,b) r H).sk = seed e r)
    (ho : (a (e,b) r H).oracle = fun U => mergeH (data e r U) b H) :
    exactWin v seed data e r T (combined b H) = winsAt p f v (supply p f v a) ((e,b),r,H) T := by
  simp only [exactWin,winsAt,supply,plan,attached_win,hs,ho,rebuild_eq]
#print axioms same_exec

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
