import Uniform2754TransportBottomDriverOuterPhysicalRaw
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
section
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

theorem shadow (c b : Channel sz D) (u : D → _root_.Uniform2754.Menu.Label) (pg : Raw sz Bool)
    (g : c.grant = b.grant) (p : c.payload = b.payload)
    (o : ∀ q, frame q = none → ∀ es v, c.other es q v = b.other es q v)
    (fb : ∀ q s m, frame q = some (s,m) → ∀ es v y, c.fiber es q v y = b.fiber es q v y) :
    c.project u pg = b.project u pg := by
  induction pg with
  | done => rfl
  | ask q k ih =>
    rw [Channel.ask_project,Channel.ask_project]
    simp only [ih]
    funext es rel
    cases h : frame q with
    | none => simp only [Channel.hashBranch,o q h]
    | some z =>
      obtain ⟨s,m⟩ := z
      simp only [Channel.hashBranch,fb q s m h]
  | sign m k ih =>
    rw [Channel.sign_project,Channel.sign_project]
    funext es rel
    simp only [ih,Channel.signBranch,g,p]
end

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

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2))
def connect (b : FibTab) : Network :=
  {z with fallback := {z.fallback with digest := fun es q y => takeAt (frame q) b y (z.fallback.digest es q y)}}
def linked (b : FibTab) := ((connect z b).machine (Q-2) U).driver U Q d
set_option maxRecDepth 1100
set_option backward.isDefEq.respectTransparency true


theorem proj_eq (c : Channel sz D) (u : D → _root_.Uniform2754.Menu.Label) (pg : Raw sz Bool) :
    c.proj u frame pg = c.project u pg := by
  unfold Channel.proj Channel.project
  rfl
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
