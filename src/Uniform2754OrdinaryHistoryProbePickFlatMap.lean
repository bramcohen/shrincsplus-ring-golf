import Uniform2754OrdinaryHistoryProbePickLabels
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
variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
open Paired Wide.History2754.Witness
variable {G : Type} [Fintype G]
def common (r : H → Choice) (b : H → Run) := openOwners r b
def eligibleLate (b : H → Run) := univ.filter fun j => b j=.dark
def extra (r : H → Choice) (b : H → Run) := eligibleLate b \ common r b
theorem commonSub (r : H → Choice) (b : H → Run) : common r b ⊆ eligibleLate b :=
 fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
abbrev Named (D E G : Type) (r : H → Choice) (b : H → Run) :=
 Full (D ⊕ E) G (↥(common r b)) (↥(extra r b))
def front (r : H → Choice) (b : H → Run) (x : Named D E G r b) :=
 separate (x.1.trans (Function.Embedding.subtype _))
def back (r : H → Choice) (b : H → Run) (x : Named D E G r b) :=
 x.2.trans (nextSide (common r b) (eligibleLate b))
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
