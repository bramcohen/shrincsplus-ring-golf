import Uniform2754OrdinaryHistoryProbePickMarket
import Uniform2754OrdinaryHistoryProbeSwap
import Uniform2754OrdinaryHistoryEvidenceReplay
import Uniform2754OrdinaryReplayBill
import Uniform2754OrdinaryHistoryOmitWhole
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
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
 {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
 {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}
variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
 {g : H → Status} {M A N : H → ℚ}
open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)
def multiplier (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run) (j : H) :=
 Paired.cost (g j) u 7 (defer r j) (r j) * Wide.fee u 8 (afterwards 7 g defer r j) (b j)
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
