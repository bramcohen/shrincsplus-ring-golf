import Uniform2754OrdinaryHistoryProbePickAuction
import Uniform2754OrdinaryHistoryProbePickPacket
import Uniform2754OrdinaryHistoryProbePoolIndex
import Uniform2754OrdinaryHistoryProbeSignedInvoice
import Uniform2754OrdinaryHistoryDrawRate
import Uniform2754OrdinaryHistoryProbeSeamDelay
import Uniform2754OrdinaryHistoryProbeOwnerCensus
import Uniform2754OrdinaryHistoryProbeSignedObserve
import Uniform2754OrdinaryHistoryProbeOwnerSplitLate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}
open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]
open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq X]
 {b : H → Run} {r : H → Choice} {A B : Chart} (d : Fin 4) (Z : H → Finset X)
 (e : N ⊕ Fin n ≃ H) (C : N → Center.Row p w) (q : Vector11)
 (outside : ∀ j,e (.inl j) ∉ eligibleLate b) (fixedC : ∀ j,Z (e (.inl j))=(C j).pool)
 (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
abbrev Quad := ↥(Tree.words 4)
include outside fixedC in
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
