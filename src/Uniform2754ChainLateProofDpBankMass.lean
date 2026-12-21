import Uniform2754ChainLateProofDpCensusMass
import Uniform2754ChainLateProofDpBankPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool)

theorem bank_mass {banks : ℕ → Bank} (h : bankColumns banks)
    (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse (bankCost banks) n j :=
  priced_mass k p coarse (bankCost banks) (bankCost_nn banks) (bank_prices h hj)
    hn long hj gridmem

#print axioms bank_mass
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
