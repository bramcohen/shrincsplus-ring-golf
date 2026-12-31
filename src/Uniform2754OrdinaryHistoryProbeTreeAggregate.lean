import Uniform2754OrdinaryHistoryProbeTreeJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Tree
inductive Leaves where
 | leaf (s : Bool)
 | node (x y : Leaves)
 deriving DecidableEq
def wire : Leaves → Wire
 | .leaf s => (s,0,0)
 | .node x y => glue (wire x) (wire y)
def pair (x : Leaves × Leaves) := Leaves.node x.1 x.2
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
