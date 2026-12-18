import Uniform2754TransportBottomDriverOuterServiceReads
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
set_option maxRecDepth 1300
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place}
theorem cfg_sync (z : Config) {y : z.Outcome} (u : z.actual U z.fuel y) (v : z.actual T z.fuel y)
    (ext : ∀ k, ¬LocalKey k → U k = T k)
    (me : z.menus U y u = z.menus T y v) : z.cfg U y u = z.cfg T y v := by
  let toCode (e : Table) (a : Owner z.m → Accepted) := z.setup (evidence z.policy e) y
    (fun i => (QueueSite.marks a i).excluded)
  exact (congrArg (toCode U) me).trans
    (congrArg (fun x => z.setup x y (fun i => (QueueSite.marks (z.menus T y v) i).excluded)) (known_evidence z.policy U T ext))
#print axioms cfg_sync
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
