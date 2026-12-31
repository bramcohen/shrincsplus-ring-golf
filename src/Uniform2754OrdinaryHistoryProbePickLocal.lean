import Uniform2754OrdinaryHistoryProbePickActive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]
open Paired
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
 (r : H → Choice) (b : H → Run) (y : Named D E G r b)
def both (e : E → Wide.Ticket) (g : G → Wide.Ticket) : Wide.Bids H :=
 (writeAt (front r b y).2 e,writeAt (back r b y) g)
def atOwner (o : Wide.Bids H) (j : H) : PairBid := (o.1 j,o.2 j)
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
