import Uniform2754TransportBottomDriverOuterPhysicalOther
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
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (b : FibTab)
set_option maxRecDepth 950
variable (g : _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
set_option maxHeartbeats 500000

theorem payload_eq :
    (((z.substitute g).machine (Q-2) U).channels U Q d).payload =
      ((z.machine (Q-2) U).channels U Q d).payload := by
  funext es m v y
  exact congrFun (congrFun (congrFun (z.same_issue (Q-2) U g) es) m) y
theorem other_eq (q : Query) (h : frame q = none) (es : _root_.Uniform2754.Compiler.History z.sz)
    (v : _root_.Uniform2754.Compiler.View (Empty × Coord)) :
    (((z.substitute g).machine (Q-2) U).channels U Q d).other es q v =
      ((z.machine (Q-2) U).channels U Q d).other es q v :=
  z.same_other (Q-2) U d g frame es q h
#print axioms payload_eq
#print axioms other_eq

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
