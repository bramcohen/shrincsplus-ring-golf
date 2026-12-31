import Uniform2754ChainRimFees
import Uniform2754ChainRimRelease
import Uniform2754OrdinaryHistoryProbePickBandsMatrix
import Uniform2754FinalBalance21
import Uniform2754OrdinaryHistoryProbePickNetTable
import Uniform2754OrdinaryHistoryProbePickMarket
import Uniform2754OrdinaryHistoryProbeSwap
import Uniform2754OrdinaryHistoryEvidenceReplay
import Uniform2754OrdinaryReplayBill
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754FinalOccurrence21
import Uniform2754OrdinaryHistoryDrawPrecise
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
open Wide.History2754.Witness.Repeated Bands
variable {g : H → Status} {u : ℕ} {j : H}
def startsAt (u : ℕ) (S : Status) (d : Fin 4) (a : ℚ) : Prop :=
 ∀ {w i k : ℕ}, 28 + d.val ≤ i → i < 36 → k ≤ 8 →
   startCost u w i k S ≤ a
def firstMenu (d : Fin 4) (far : Bool) (credit : ℕ) (flag : Bool) :=
 ∑ k ∈ Repeated.depths far credit,
   Repeated.fee (28+d.val) k (Repeated.allowed far k credit) 1 flag
def anchor (d : Fin 4) (flag : Bool) := Repeated.fee (28+d.val) 0 {0} 1 flag
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
