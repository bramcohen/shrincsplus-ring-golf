import Uniform2754OrdinaryHistoryOmitRaw
import Uniform2754OrdinaryHistoryOmitRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000
def keptLayers (C : Costs) (cut : ℕ) : Rates := fun k i =>
 let n := i.val+1
 if n ≤ 2 then 0 else
 ∑ j : Fin 44, if h : covers j then
   let d : Fin 4 := ⟨j.val-28,by unfold covers at h;omega⟩
   Load.unitCap k * rawKept (Event.width k) cut d (C k n d)
   else 0
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
