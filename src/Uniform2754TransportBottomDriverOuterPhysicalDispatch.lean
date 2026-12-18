import Uniform2754TransportBottomDriverOuterPhysicalPublic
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

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable {Q : ℕ} (z : Dispatch Q) (b : FibTab)
def adapter (x : Network) (j : FibTab) := x.substitute (sampled x j)
theorem seen_unchanged (w : Network) (r : _root_.Uniform2754.Compiler.History w.sz → Query →
    Option _root_.Alias29.Digest.Answer → BitVec 256) (Q : ℕ) (U : Table) :
    (w.substitute r).seen Q U = w.seen Q U := by
  funext p
  apply propext
  simp only [Network.seen,actualMask,Joint.Services.bits,_root_.Uniform2754.Compiler.Tape.Config.good,Joint.Services.core,
    _root_.Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active.successes,
    Network.start,Network.specs,Network.rows,Network.runtime,Network.substitute]
def plugged : Dispatch Q where
  select R k := adapter (z.select R k) b
  exterior R U t k := congrArg (fun x => adapter x b) (z.exterior R U t k)
  consistent R U t k := by
    simp only [adapter,seen_unchanged]
    exact z.consistent R U t k
theorem applied (T : Table) : (plugged z b).applyAt T = adapter (z.applyAt T) b := by
  unfold Dispatch.applyAt Dispatch.status
  simp only [plugged,adapter,seen_unchanged]
theorem actor (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) :
    (((plugged z b).applyAt U).machine (Q-2) U).driver U Q d =
      direct (z.applyAt U) Q U d (sampled (z.applyAt U)) b := by
  rw [applied]
  rfl
#print axioms actor

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
