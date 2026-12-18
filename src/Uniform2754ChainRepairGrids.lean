import Uniform2754ChainRepairBillsInt
import Uniform2754ChainRepairVisitsReady
import Uniform2754ChainRepairExactReady
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Visits

theorem key7 : firstOK 7 := by
  intro k d h
  rw [mode]
  split
  · exact Data.exact7 k d (by omega)
  exact Data.allVisit (by omega)

theorem key8 : firstOK 8 := by
  intro k d h
  rw [mode]
  split
  · exact Data.exact8 k d (by omega)
  exact Data.allVisit (by omega)

theorem keys : ready := by
  intro k d h
  rw [mode]
  split
  · exact Data.exact8 k d (by omega)
  exact Data.allVisit (by omega)

theorem priceBoth (q z n : ℕ) (k : Fin 3) (e : n≤q) (A : Archive) (proof : Good q z A) :
    Plan.repairedCeiling q z n k 28 (census A.value28) ∧
    Plan.repairedCeiling q z n k 32 (census A.value32) :=
  joinBills q z n k e A keys key7 key8 proof

theorem rawPrices (q z n : ℕ) (k : Fin 3) (e : n≤q) :
    Plan.repairedCeiling q z n k 28 (census (directTable q z).value28) ∧
    Plan.repairedCeiling q z n k 32 (census (directTable q z).value32) :=
  priceBoth q z n k e _ (directGood q z)
#print axioms rawPrices
end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

