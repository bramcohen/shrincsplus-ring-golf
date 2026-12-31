import Uniform2754TransportBottomDriverOuterPublic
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
open Wide.Scan2754 (Input event event_mono collect gathered)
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
def takeAt (z : Option (Salt × Message)) (fib : FibTab) (y : Option Answer) (v : BitVec 256) :=
 match z with
 | some j => fib (j,y)
 | none => v
def patch (c : Channel sz D) (fib : FibTab) : Channel sz D :=
 {c with fiber := fun es a v y => takeAt (frame a) fib y (c.fiber es a v y)}
def attach (x : Scene) (fib : FibTab) : Scene :=
 {x with source := fun d y S => patch (x.source d y S) fib}
open _root_.Uniform2754.Compiler.Tape (wrapped players)
variable {K B : Type} {n : ℕ}
 (w : _root_.Uniform2754.Menu.Transport.QueueSite.Layout K)
 (a : K → Accepted) (u : Setup K B)
 (draw : Output K → _root_.Uniform2754.Menu.Label → _root_.Uniform2754.Menu.Extra)
 (d : _root_.Uniform2754.Compiler.Tape n) (c : FibTab → Channel sz (K × Coord))
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
