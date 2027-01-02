import Uniform2754OutsideTripleCalendar
import Uniform2754OrdinaryHistoryProbeRoll
import Uniform2754OutsideTripleResidual
import Uniform2754OutsideTripleResidualGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} (k : Fin 3) (j : ℕ)
def routesOf (a : Bucket n) (r : Ticket) : Routes n := (fun h => (a h).1,r.1)
def routePrice (W : Routes n → ℚ) := Load.unitCap k * avg fun y => W y * rollRate k y j

theorem weightedRoutes (hj : j < 44) (W : Routes n → ℚ) :
    (avg fun a : Bucket n => Load.unitCap k *
      avg fun r : Ticket => W (routesOf a r) * Masks.ind (deepAt j k n a r)) =
    routePrice k j W := by
  rw [avgTimes,routePrice]
  apply congrArg (fun z => Load.unitCap k * z)
  have e := avgCongr (packedRoster n) (fun a =>
    W (routesOf a.1 a.2) * Masks.ind (deepAt j k n a.1 a.2))
  rw [avgProd (A:=Bucket n) (B:=Ticket),avgProd (A:=Bare n) (B:=Panels n)] at e
  apply e.trans
  rw [avgCongr (endPack n),avgProd]
  apply congrArg avg
  funext y
  have eq (z : Ends n) :
      (avg fun w => W y * Masks.ind (deepAt j k n
        (growAll (endAssign y z) w).1 (growAll (endAssign y z) w).2)) =
      W y * (routeInside k j y * Masks.ind (terminalPass k y z)) := by
    rw [avgTimes,←routeSplit]
    have h := allWords k j (fillBare (endAssign y z)) hj
    simp_rw [changePanel] at h
    exact congrArg (fun u => W y * u) h
  change (avg fun z => avg fun w => W y * Masks.ind (deepAt j k n
    (growAll (endAssign y z) w).1 (growAll (endAssign y z) w).2)) = _
  simp_rw [eq]
  rw [avgTimes,avgTimes,guardPrice]
  simp_rw [routeInside,byMasksEq,rollRate]

def marks (v : Names n) (y : Routes n) :=
  let a := skeleton y
  let f := firstFrame k a.2 j
  let p := Event.tapes k a.1
  f.marker p (j+1) (far v.1) 0 (v.2 0) ∧
    f.marker p (j+1) 1 1 (v.2 1) ∧
    f.marker p (j+1) (near v.1) (size (near v.1)) (v.2 2)

theorem pinRule (hj : j ≤ 27) (v : Names n) (a : Bucket n) (r : Ticket) :
    pins j k a r v ↔ marks k j v (routesOf a r) ∧ deepAt j k n a r := by
  have hx (i : Fin n) : ((skeleton (routesOf a r)).1 i).1 = (a i).1 := by
    simp only [skeleton,physical,fillBare,growAll,grow,endAssign,routesOf]
  have hp := sameHelperPaths k (skeleton (routesOf a r)).1 a hx
  have hr : (skeleton (routesOf a r)).2.1 = r.1 := by
    simp only [skeleton,physical,fillBare,growAll,grow,endAssign,routesOf]
  unfold marks firstFrame
  simp only [hp,(sameRoute k hr).1]
  constructor
  · exact fun h => ⟨h.2,h.1.1⟩
  rintro ⟨m,d⟩
  refine ⟨⟨d,?_⟩,m⟩
  rw [min_eq_left (by omega : 11 ≤ 45-j)]
  exact calendarBlocked (s:=v.1) m.1 m.2.1 m.2.2

theorem routePin (hj : j ≤ 27) (v : Names n) :
    pinCost j k v = routePrice k j (fun y => Masks.ind (marks k j v y)) := by
  rw [←weightedRoutes k j (by omega)]
  unfold pinCost
  apply congrArg avg
  funext a
  apply congrArg (fun f => Load.unitCap k * avg f)
  funext r
  rw [pinRule k j hj]
  unfold Masks.ind
  split_ifs <;> simp_all

theorem routeRest (hj : j ≤ 27) (n : ℕ) :
    occurrenceCost (rest j) k n =
    routePrice (n:=n) k j (fun y => Masks.ind (¬∃ v, marks k j v y)) := by
  rw [←weightedRoutes k j (by omega)]
  unfold occurrenceCost
  apply congrArg avg
  funext a
  apply congrArg (fun f => Load.unitCap k * avg f)
  funext r
  simp_rw [rest,shape_iff_pins,pinRule k j hj,exists_and_right]
  unfold Masks.ind
  split_ifs <;> simp_all

#print axioms routePin
#print axioms routeRest
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
