import Uniform2754OutsideTripleRoutes
import Uniform2754OutsideTripleResidualGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def orderedRoutes (j : Fin 44) : Rates := fun k i =>
 if h : 3 ≤ i.val+1 then
  if inRange j ∧ 5 ≤ k.val+j.val then
   ((i.val+1).descFactorial 3:ℚ) * ∑ s : Fin 3,
    routePrice k j.val (fun y => Masks.ind (marks k j.val (s,firstThree h) y))
  else 0
 else 0
theorem ordered_eq (j : Fin 44) : ordered j = orderedRoutes j := by
  funext k i
  by_cases h : 3 ≤ i.val+1
  · by_cases t : inRange j
    · by_cases u : 5 ≤ k.val+j.val
      · simp only [ordered,orderedRoutes,dif_pos h,if_pos t,if_pos (And.intro t u),
          routePin k j.val t.2]
      have no (a : Bucket (i.val+1)) (r : Ticket) (v : Names (i.val+1)) :
          ¬pins j.val k a r v := by
        intro e
        have := shapeAge (pins_shape e)
        omega
      simp [ordered,orderedRoutes,pinCost,t,u,h,no,Masks.ind,avgConst]
    simp [ordered,orderedRoutes,h,t]
  simp [ordered,orderedRoutes,h]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
