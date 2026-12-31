import Alias29LiteralBridge
import Alias29CertPlan
import Alias29CostLiteral
import Alias29ContactsWaveBill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
def pairedRate : RawRates := fun k n => occurrenceCost shallow k n
def deepRate : RawRates := fun k n => ∑ j : Fin 44, occurrenceCost (deepAt j.val) k n
def during (x : RawRates) : RawRates := fun k n => if n < edgeCut k then x k n else 0
theorem lowSplit : tableCost repairRate = smallBill pairedRate + smallBill deepRate := by
 rw [smallSplit]
 exact tablePlus (fun k i => pairedRate k (i.val+1)) (fun k i => deepRate k (i.val+1))
end
end Short2755.Primary.RootGame.Alias29.Reentry
