import Uniform2754ChainLateProofDpBankTotal
import Uniform2754ChainLateProofDpBankMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

theorem wordBank_columns : bankColumns wordBank :=
  fun b _ => ⟨_,wordBank_counts b⟩

theorem bankCost_wordBank : bankCost wordBank = censusPrice := by
  funext l d t last
  exact wordBank_price (t/4) (l ++ d) (CensusDp.failWord t last)

#print axioms bankCost_wordBank

namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile) (coarse : Bool)

theorem wordBank_mass (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse (bankCost wordBank) n j :=
  bank_mass k p coarse wordBank_columns hn long hj gridmem

#print axioms wordBank_mass
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
