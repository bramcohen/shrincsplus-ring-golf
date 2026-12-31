import Uniform2754OrdinaryHistoryProbePoolAverage
import Uniform2754OrdinaryHistoryProbeRimIndependent
import Uniform2754OrdinaryHistoryProbeOrderedPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
local instance indexProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {r : Routing J} {d : Targets J}
abbrev SampleIndex := ↥(Tree.words 4) × ↥(Tree.words 4) × Col × UnitRank × UnitRank
def target (d : Targets J) (t : SampleIndex) := d.last t.1 t.2.1 t.2.2.1
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
