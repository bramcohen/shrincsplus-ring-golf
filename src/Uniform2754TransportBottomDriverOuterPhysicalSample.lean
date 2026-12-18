import Uniform2754TransportBottomDriverOuterMeterReduced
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

def billed (m : InputAt (E × FibTab) → Table → ℚ) :=
  (draws (fibLaw ξ dec) (freshScenes x)).ev (fun i => (counting Table).ev (m i))
theorem exact_billed (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (m : InputAt (E × FibTab) → Table → ℚ) (nn : ∀ i T, 0 ≤ m i T) :
    ENNReal.ofReal (billed ξ dec x m : ℝ) =
      avg ξ (fun e => expectedValue (salts (x e)) fun r => avg (counting Table) fun T =>
        expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
          ENNReal.ofReal (m ((e,fib),r,H) T:ℝ)) := by
  rw [billed,←avg_nonneg _ _ (fun i => mean_nn _ _ (nn i)),draw_avg ξ dec x law]
  apply congrArg (avg ξ)
  funext e
  apply congrArg (expectedValue _)
  funext r
  rw [←Joint.Services.commute]
  simp only [avg_nonneg (counting Table) _ (nn _)]
#print axioms exact_billed

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
