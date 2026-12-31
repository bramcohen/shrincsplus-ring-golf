import Uniform2754ChainPhysicalInvoiceSplit
import Uniform2754OrdinaryHistoryProbePickNetTable
import Uniform2754OrdinaryHistoryProbePickMarket
import Uniform2754OrdinaryHistoryProbeSwap
import Uniform2754OrdinaryHistoryEvidenceReplay
import Uniform2754OrdinaryReplayBill
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754FinalOccurrence21
import Uniform2754FinalLoads21
import Uniform2752LedgerCore
import Uniform2754DrawPrice
import Alias29Moment
import Uniform2754PairedLowComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false
theorem charge_rescale (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002) (x : ℚ) :
  Ledger2752.charge S x = 5713/4379 * Ledger2754.charge x := by
 unfold Ledger2752.charge Ledger2754.charge Uniform2754.scale
 rw [hS]
 ring
theorem paired_candidate (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002) :
  Ledger2752.charge S (smallBill pairedRate) ≤ 5713/4379 * (2786815191/10^6) := by
 rw [charge_rescale S hS]
 have h := Uniform2754.PairedLow.primaryLowClosed
 linarith only [h]
#print axioms charge_rescale
#print axioms paired_candidate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
