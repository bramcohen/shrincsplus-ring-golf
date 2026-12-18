import Uniform2754TransportBottomDriverOuterSliceEffective
import Uniform2754TransportBottomDriverOuterSliceAssembly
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

variable {f : Failures} (h : usable f) (t : E → Carry)
set_option maxRecDepth 3200
open Physical

variable (p : E → Basis) {f : Failures} (h : usable f)
theorem slice_effective (supplied : ∀ y, PhysicalData (freshScenes (originalScenes (f:=f) p)) Q y)
    (good : ∀ y, (Joint.tablesOf (freshScenes (originalScenes (f:=f) p)) Q supplied y).cfg.good =
      (originalScenes (f:=f) p y.1.1).z.good)
    (nn : ∀ y T d, 0 ≤ (supplied y).fee T d)
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF ((encoded (f:=f) p) e)) fun fib => expectedValue (ST ((encoded (f:=f) p) e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF ((encoded (f:=f) p) e)), ∀ H ∈ support (ST ((encoded (f:=f) p) e)),
      (supplied ((e,fib),r,H)).fee T d ≤ retryBill (originalScenes (f:=f) p) Q h (fun e => (p e).t) e r T d fib H + other e r T d fib H) :
    Joint.residualMean (fibLaw ξ (encoded (f:=f) p)) (freshScenes (originalScenes (f:=f) p)) Q supplied ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  exact slice_rows ξ (encoded (f:=f) p) (originalScenes (f:=f) p) Q supplied h (fun e => (p e).t) good (supply_eq p h) nn other b pos rest due
#print axioms slice_effective
#print axioms slice_rows
#print axioms supply_eq

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754

