import Uniform2754TransportBottomDriverOuterCharged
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


open Physical
def wired (p : Basis) (fib : FibTab) : Basis := {p with source := fun d y S => patch (p.source d y S) fib}
variable (p : E → Basis) {f : Failures} (h : usable f)
def encoded (e : E) := decoder (p e).value f
def actualScenes (j : E × FibTab) := (wired (p j.1) j.2).scene f
def originalScenes (e : E) := (p e).scene f
include h in
theorem supply_eq (e : E) :
    (originalScenes (f:=f) p e).dist = decodeLaw (encoded (f:=f) p e) := by
  by_cases hs : strong f
  · simp only [originalScenes,Basis.scene,dif_pos hs,encoded]
  simp only [originalScenes,Basis.scene,dif_neg hs,dif_pos h,encoded]
#print axioms supply_eq

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
