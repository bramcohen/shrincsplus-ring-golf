import Uniform2754OrdinaryHistoryProbeCensus
import Uniform2754OrdinaryHistoryProbeSeamReport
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
variable {B : Type} [DecidableEq B] {R : Finset Point} {D : ℚ}
structure Reach (R : Finset Point) (hit : Report R → Finset B) where
 common : Finset R
 extra : B → Finset R
 fixed : common.card ≤ 32
 localBound : ∀ q,(extra q).card ≤ 6
 dark : hit none = ∅
 support : ∀ a : Atom R,∀ b ∈ hit (some a),a.1 ∈ common ∨ a.1 ∈ extra b
variable {hit : Report R → Finset B} (r : Reach R hit)
include r
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
