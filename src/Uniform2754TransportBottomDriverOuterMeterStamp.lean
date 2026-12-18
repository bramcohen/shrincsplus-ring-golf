import Uniform2754TransportBottomDriverOuterMeterComplete
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
attribute [local irreducible] frame opening
namespace Network
variable (x : Network) (Q : ℕ) (g : DigGame) (r : Starts) (h : DigTab)
    (U : Table) (d : Tape (Q-2))
def seen (U : Table) := actualMask (x.start (Q-2)) x.specs U
theorem seen_same :
    actualMask (x.observed Q g r h) (x.cells g r h) U = x.seen Q U := by
  funext p
  apply propext
  simp only [actualMask,bits,Config.good,core,successes,observed,cells,seen,start,specs,rows,runtime]
def tag := alarm (x.start (Q-2)) x.specs U Q d (x.feed (Q-2) U) g r h (2^40)
theorem tagged (L : ℕ) (perm : permitted (Q-2) L) :
    x.tag Q g r h U d →
      alarm (x.start (Q-2)) x.specs U Q d (x.feed (Q-2) U) g r h L := by
  rcases perm with e|⟨e,hq⟩
  · subst L; exact id
  subst L
  unfold tag alarm endingAt Channel.ending
  rw [Scene.both (Q-2) r h _ _ (2^40) (Q-2) _ hq le_rfl]
  exact id
#print axioms seen_same
#print axioms tagged
end Network
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
