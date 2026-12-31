import Uniform2754OrdinaryHistoryProbePickProject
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
open Paired Wide.History2754.Witness
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
 (r : H → Choice) (b : H → Run) (y : Named D E G r b)
def firstOwners := univ.image (front r b y).1
def unspent := openOwners (Witness.block (firstOwners r b y) r) b
def clip (d : PairBid) : Wide.Bids H :=
 (fun j => if j ∈ unspent r b y then d.1 else none,
  fun j => if j ∈ eligibleLate b then d.2 else none)
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
