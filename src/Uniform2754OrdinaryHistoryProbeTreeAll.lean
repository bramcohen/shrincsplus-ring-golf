import Uniform2754OrdinaryHistoryProbeTreePaths
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Tree
abbrev SetOfPaths := Finset (List Bool)
def words : ℕ → SetOfPaths
 | 0 => {[]}
 | n+1 => extend (words n) (words n)
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
