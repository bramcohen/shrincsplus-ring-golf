import Alias29Balance
import Alias29FullBundle
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
theorem selectedPlan : Certified candidatePlan :=
  certifiedFromSizes fun i => (fullBundle i).1
theorem ordinaryDirect :
    tableCost (quoteOwners candidatePlan) ≤ 1326651237/10^11 :=
  (checkedDirect fullTable).trans tightDirect.2
theorem ordinaryMean :
    tableCost (quoteFirst candidatePlan) ≤ 2840308814/10^11 :=
  (checkedMean fullTable).trans tightMean.2
theorem residualLedger {p l v d : ℚ}
    (pair : smallBill pairedRate ≤ p/10^6)
    (deep : smallBill deepRate ≤ l/10^6)
    (both : largeBill (during bothRate) ≤ v/10^6)
    (rest : largeBill (during deepRate) ≤ d/10^6)
    (pool : p+l+v+d ≤ 896448762/100000)
    (hd : v+d ≤ 303199999/100000) (hm : p+l ≤ 11596) :
    External.Ledger actualLaw largeLaw (regFee p l) (highFee v d) :=
  pricedBalance fullTable selectedPlan pair deep both rest pool hd hm
#print axioms selectedPlan
#print axioms ordinaryDirect
#print axioms ordinaryMean
#print axioms residualLedger
end
end Short2755.Primary.RootGame.Alias29.Reentry
