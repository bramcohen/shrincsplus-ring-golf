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

def residualRoutes (j : Fin 44) : Rates := fun k i =>
  if i.val+1 < minLoad k.val j.val then 0 else
    if inRange j then routePrice (n:=i.val+1) k j.val
      (fun y => Masks.ind (¬∃ v, marks k j.val v y))
    else if covers j then 0 else
      Load.unitCap k * avg (fun y : Routes (i.val+1) => rollRate k y j.val)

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

theorem residual_eq (j : Fin 44) : residual j = residualRoutes j := by
  funext k i
  by_cases h : i.val+1 < minLoad k.val j.val
  · rw [(floorCut h).1,residualRoutes,if_pos h]
  have lo : ¬i.val+1 ≤ 2 := by
    have z : 3 ≤ minLoad k.val j.val := by unfold minLoad; split <;> decide
    omega
  by_cases t : inRange j
  · simp only [residual,residualRoutes,if_neg h,if_neg lo,if_pos t,routeRest k j.val t.2]
  simp only [residual,residualRoutes,if_neg h,if_neg lo,if_neg t,remaining,panelTotal k j.val j.isLt]

theorem routeTotals :
    totalOrdered = ∑ j, tableCost (orderedRoutes j) ∧
    totalResidual = ∑ j, tableCost (residualRoutes j) := by
  simp_rw [totalOrdered,totalResidual,ordered_eq,residual_eq]
  constructor <;> trivial

def physicalRoutes (j : Fin 44) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else
    if inRange j then routePrice (n:=i.val+1) k j.val
      (fun y => Masks.ind (∃ v, marks k j.val v y)) else 0

theorem physical_eq (j : Fin 44) : physicalThree j = physicalRoutes j := by
  funext k i
  by_cases t : inRange j
  · by_cases h : i.val+1 ≤ 2
    · simp only [physicalThree,physicalRoutes,if_pos h]
    simp only [physicalThree,physicalRoutes,if_neg h,if_pos t]
    rw [←weightedRoutes k j.val j.isLt]
    unfold occurrenceCost
    apply congrArg avg
    funext a
    apply congrArg (fun f => Load.unitCap k * avg f)
    funext r
    simp_rw [shape_iff_pins,pinRule k j.val t.2,exists_and_right]
    unfold Masks.ind
    split_ifs <;> simp_all
  simp only [physicalThree,physicalRoutes,if_neg t]

#print axioms physical_eq
#print axioms routeTotals
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
