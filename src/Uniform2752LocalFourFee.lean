import Uniform2754OrdinaryHistoryProbePickNetTable
import Uniform2754OrdinaryHistoryProbePickMarket
import Uniform2754OrdinaryHistoryProbeSwap
import Uniform2754OrdinaryHistoryEvidenceReplay
import Uniform2754OrdinaryReplayBill
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754FinalOccurrence21
import Uniform2754ChainRimOwners
import Uniform2754ChainRimWarmCore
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
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H : Type} [Fintype H] [DecidableEq H]
open Assignment PhysicalSum
namespace BatchData
variable (d : Fin 4)
open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)
open Signed
variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
 (score : (D ↪ H) → H → ℕ) (early late : Chart)
variable (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)
def idleLabel (y : Named D early.D late.D r b) (j : H) : Prop :=
 (picks early late).Nonempty ∧ (∀ i, (y.1 i).val ≠ j) ∧ j ∉ univ.image (Assignment.back r b y)
def fee1 (y : Named D early.D late.D r b) (j : H) (flag : Bool) : ℚ :=
 if idleLabel early late r b y j then
  Reentry.Partial.Warm.basicWeight (PhysicalSum.ChainRim.status g r b j) 1 flag
 else unitFee d root score early late y u g j flag
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
