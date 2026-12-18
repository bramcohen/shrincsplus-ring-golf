import Uniform2754TransportBottomDriverOuterPhysicalRoute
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


def sampled (es : _root_.Uniform2754.Compiler.History z.sz) (k : Query) (y : Option _root_.Alias29.Digest.Answer) :=
  takeAt (frame k) b y (z.fallback.digest es k y)



variable (G : FibTab → _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
def respects := ∀ (i j : FibTab) s l k, frame k = some (s,l) → ∀ es y, i ((s,l),y) = j ((s,l),y) → G i es k y = G j es k y

theorem diverse (c : Channel sz D) (F : FibTab → Channel sz D)
    (hp : ∀ (i j : FibTab) s l k, frame k = some (s,l) → ∀ es v y, i ((s,l),y) = j ((s,l),y) →
      (F i).fiber es k v y = (F j).fiber es k v y) :
    Public (fun i => varied c (F i).fiber) where
  gr _ _ := rfl
  pl _ _ := rfl
  ot _ _ := rfl
  fb := hp
theorem adapted_public (hp : respects z G) : Public (fun i => altChannel z Q U d (G i)) :=
  diverse ((z.machine (Q-2) U).channels U Q d)
    (fun i => (((z.substitute (G i)).machine (Q-2) U).channels U Q d))
    (fun i j s l k h es _ y he => hp i j s l k h es y he)
#print axioms adapted_public

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
