import Uniform2754TransportBottomDriverOuterPlayer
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

open _root_.Uniform2754.Compiler.Tape
open Stopped.Reader
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer)
def fibLaw : Law (E × FibTab) :=
  let p := fun e => SF (dec e)
  let s := fun e => Mixed.fixedSample (p e)
  _root_.Uniform2754.Compiler.Tape.Outer.project (Mixed.law ξ p s) (Mixed.event p s)
theorem fib_avg (f : E × FibTab → ℝ≥0∞) :
    avg (fibLaw ξ dec) f = avg ξ (fun e => expectedValue (SF (dec e)) (fun fib => f (e,fib))) := by
  unfold fibLaw
  rw [project_avg]
  exact (Mixed.exact_law ξ _ _ f).symm
theorem swap_draw {A B : Type} (p : ProbComp A) (u : ProbComp B) (f : A → B → ℝ≥0∞) :
    expectedValue p (fun a => expectedValue u (f a)) =
    expectedValue u (fun b => expectedValue p (fun a => f a b)) := by
  have e := real_ev (evalSPMF_bind_bind_swap p u (fun x y => pure (x,y))) (fun z => f z.1 z.2)
  simpa only [expectedValue_bind,expectedValue_pure] using e
def freshScenes (x : E → Scene) (j : E × FibTab) := attach (x j.1) j.2
variable (x : E → Scene)
def salts (s : Scene) := tab (fun (_ : Message) => (config s.game).r0Dist)
theorem draw_avg (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (f : InputAt (E × FibTab) → ℝ≥0∞) :
    avg (draws (fibLaw ξ dec) (freshScenes x)) f =
      avg ξ fun e => expectedValue (salts (x e)) fun r =>
        expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H => f ((e,fib),r,H) := by
  rw [draws,inputs_avg,fib_avg]
  apply congrArg (avg ξ)
  funext e
  simp only [freshScenes,attach,Scene.supply,law]
  exact swap_draw _ _ (fun fib r => expectedValue (ST (dec e)) fun H => f ((e,fib),r,H))
#print axioms draw_avg

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
