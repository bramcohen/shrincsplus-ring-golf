import Uniform2754OutsideTripleHistoricalGuard
import Uniform2754OutsideTripleOrdered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Contacts Batch
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def pointGuardTotal : Rates := fun k i =>
  pointTotal k i * (2050 / 2048)^3 * guardOnly (i.val+1)

theorem pointGuardNumeric :
    tableCost pointGuardTotal * 10^6 ≤ 316236874780696994351416426422 := by
  decide +kernel

#print axioms pointGuardNumeric
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
