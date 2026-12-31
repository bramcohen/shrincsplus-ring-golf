import Uniform2754OrdinaryHistoryProbeSignedBlend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
namespace Blend
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
 (j0 : J) (v : J → ℚ)
variable {hit : Report (entire w) → Finset Probe} {fire : Leaf w J → Finset Probe}
 (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
 (ok : Fits w hit) (sub : ∀ x j,fire (x,j) ⊆ hit x)
include tot low
include ok sub
omit tot low ok sub in
end Blend
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
