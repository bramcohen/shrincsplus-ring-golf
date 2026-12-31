import Uniform2754TransportBottomDriverOuterMeterFlow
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
open Channel
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)
variable (f : Feed sz) (δ : Dig) (r : Starts) (H : DigTab) (z : Common sz) (tt : Place → Spec sz)
structure Routed : Prop where
 tree : c.tree = z.tree
 targets : atQuery c ss U = atQuery z tt U
 ordinary : ∀ es q, frame q = none → (response c ss U d).read es q = (response z tt U d).read es q
 framed : ∀ es q j, frame q = some j → f.digest es q (H j) = (response z tt U d).read es q
 issue : ∀ es m, f.issue es m (opening δ r H m) = (response z tt U d).sign es m
variable (route : Routed c ss U d f δ r H z tt)
include route in
include route in
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
