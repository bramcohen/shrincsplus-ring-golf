import Uniform2754TransportBottomDriverOuterServiceSpec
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
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable (c : Common sz) (ss : Place → Spec sz) (d : Tape n)
def assemble (r : Place → Table) : Panel sz := fun p => entry c (ss p) p (r p) d
def family (p : Place) (r : Place → Table) := mounted c (ss p) p (assemble c ss d r)
def bits (p : Place) := (core c (ss p) p).good
def commonRun (r : Place → Table) :=
 (joined c.fallback c.choice (assemble c ss d r)).driver c.tree
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
