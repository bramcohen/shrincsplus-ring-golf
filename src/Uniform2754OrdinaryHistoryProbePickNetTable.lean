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
open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)
abbrev active (g : H → Status) (r : H → Choice) (b : H → Run) (j : H) :=
 (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j).live=true
abbrev darkLabels (g : H → Status) (r : H → Choice) (b : H → Run) :=
 {j : H // ¬ active g r b j}
variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
 (score : (D ↪ H) → H → ℕ) (early late : Chart)
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
