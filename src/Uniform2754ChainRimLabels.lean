import Uniform2754ChainRimStarts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
 {r : H → Choice} {b : H → Run}
open Wide.History2754.Witness.Repeated
open Bands
variable {g : H → Status} {u : ℕ} {E G : Type} [Fintype E] [Fintype G] [DecidableEq G]
def Clear (g : H → Status) (r : H → Choice) (b : H → Run) :=
 ∀ j ∈ eligibleLate b,¬ BatchData.active g r b j
def pool (h : Clear g r b) : ↥(Assignment.common r b) ↪ darkLabels g r b :=
 ⟨fun n => ⟨n.val,h _ (commonSub r b n.property)⟩,fun _ _ e => Subtype.ext (congrArg (fun x : darkLabels g r b => x.val) e)⟩
omit [Fintype D] [Fintype E] in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
