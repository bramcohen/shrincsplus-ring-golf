import Uniform2754TransportBottomDriverOuterFib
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
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer)
    (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData (freshScenes x) Q y)
theorem residual_bound (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ (a y).fee T d)
    (cap : ℚ) (pos : 0 ≤ cap)
    (pc : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal ((a ((e,fib),r,H)).fee T d:ℝ)) ≤ ENNReal.ofReal (cap:ℝ)) :
    residualMean (fibLaw ξ dec) (freshScenes x) Q a ≤ cap := by
  suffices h : ENNReal.ofReal (residualMean (fibLaw ξ dec) (freshScenes x) Q a:ℝ) ≤ ENNReal.ofReal (cap:ℝ) from
    Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr pos)).mp h)
  let b := tablesOf (freshScenes x) Q a
  have mass : ∀ i, (b i).mass = Fintype.card Table := by intro i; simp only [b,tablesOf]
  unfold residualMean
  rw [mean_avg _ b mass _ nn,draw_avg ξ dec x law]
  refine le_trans (avg_mono ξ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro e
  refine le_trans (expectedValue_mono _ (h:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (expectedValue_const (by simp) _).le
  intro r
  rw [commute (counting Table) _ _ (fun T fib H =>
    avg (fair (Q-2)) (fun d => _root_.Uniform2754.Compiler.Tape.weighted
      (fun y => (a y).fee) (select b ((e,fib),r,H) T) d))]
  refine le_trans (avg_mono _ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro T
  rw [commute (fair (Q-2)) _ _ (fun d fib H =>
     _root_.Uniform2754.Compiler.Tape.weighted (fun y => (a y).fee) (select b ((e,fib),r,H) T) d)]
  refine le_trans (avg_mono _ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro d
  refine le_trans ?_ (pc e r T d)
  apply expectedValue_mono
  intro fib
  apply expectedValue_mono
  intro H
  unfold select
  split
  · exact le_rfl
  exact bot_le
#print axioms residual_bound

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
