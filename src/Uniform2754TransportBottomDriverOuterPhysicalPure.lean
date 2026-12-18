import Uniform2754TransportBottomDriverOuterPhysicalSampled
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


def getPlayer (a : Channel.Branch sz D) := (a [] (fun _ => false)).player
theorem rawDriver (a : Engine) (U : Table) (Q : ℕ) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) :
    a.driver U Q d = getPlayer ((a.channels U Q d).project (a.meter U).x a.c.tree) := rfl
theorem same_x (z : Network) (q : ℕ) (U : Table) : ((z.machine q U).meter U).x = zeroLabel := rfl
theorem same_tree (z : Network) (q : ℕ) (U : Table) : (z.machine q U).c.tree =
    compile z.c.pg (underCap z.c.adv q) z.c.tp z.c.pk := rfl
theorem pure_route :
    ((z.substitute g).machine (Q-2) U).driver U Q d =
      let a := z.machine (Q-2) U
      ((altChannel z Q U d g).proj (a.meter U).x frame a.c.tree [] (fun _ => false)).player := by
  rw [rawDriver,same_x,same_tree]
  simp only [Network.substitute]
  exact congrArg getPlayer (route z Q U d g zeroLabel (compile z.c.pg (underCap z.c.adv (Q-2)) z.c.tp z.c.pk))
#print axioms pure_route

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
