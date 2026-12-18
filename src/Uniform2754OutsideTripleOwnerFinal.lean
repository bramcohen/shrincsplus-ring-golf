import Uniform2754OutsideTripleOwnerPrefixCost
import Uniform2754OutsideTripleLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Contracted
open Finset Contacts Batch Tensor Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000
variable {n j : ℕ} {k : Fin 3}

def firstRow (j : Fin 44) : Rates := fun k i =>
  if _h : inRange j then if e : 4 ≤ i.val+1 then
    ((i.val+1).descFactorial 3:ℚ) * ∑ s : Fin 3,pinValue j.val k (s,firstThree (n:=i.val+1) (by omega))
    else 0 else 0

def otherRow (j : Fin 44) : Rates := fun k i =>
  if _h : inRange j then if _e : 4 ≤ i.val+1 then Narrow.multiplier (i.val+1) j.val * guardValue j.val k (i.val+1)
    else 0 else 0

theorem orderedTotal :
    totalOrdered ≤ ∑ j,tableCost (firstRow j) := by
  apply sum_le_sum
  intro j _
  apply tableMono
  intro k i
  by_cases h : inRange j
  · by_cases e : 4 ≤ i.val+1
    · simp only [ordered,firstRow,dif_pos h,dif_pos e,if_pos h,dif_pos (show 3 ≤ i.val+1 by omega)]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        pinValueBound (k:=k) h.2 (by omega : i.val+1 ≤ 28) (s,firstThree (n:=i.val+1) (by omega))) (Nat.cast_nonneg _)
    rw [Age.inactive (by intro a;exact e a.2.2),firstRow,dif_pos h,dif_neg e]
  rw [Age.inactive (by intro a;exact h a.1),firstRow,dif_neg h]

theorem residualTotal :
    totalResidual ≤ (∑ j, tableCost (otherRow j)) + outsideEdge := by
  unfold totalResidual outsideEdge
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←tablePlus]
  apply tableMono
  intro k i
  by_cases inside : inRange j
  · have no : ¬edge j := by unfold inRange at inside; unfold edge;omega
    by_cases large : 4 ≤ i.val+1
    · simp only [residual,otherRow,edgeRow,inside,large,no,false_and,if_false,
        if_true,dif_pos,if_neg (show ¬i.val+1 ≤ 2 by omega),add_zero]
      exact guardValueBound inside.2 (by omega)
    simp only [residual,otherRow,edgeRow,inside,large,no,false_and,if_false,if_true,dif_pos,add_zero]
    split
    · exact le_rfl
    exact interiorTiny (inside.2.trans (by decide)) (by omega) k
  have edgeIff : edge j ↔ ¬Ordinary2754.covers j := by
    unfold edge Ordinary2754.covers; unfold inRange at inside; omega
  by_cases small : i.val+1 ≤ 2
  · simp [residual,otherRow,edgeRow,small,inside,show ¬3 ≤ i.val+1 by omega]
  simp [residual,otherRow,edgeRow,remaining,inside,small,edgeIff,show 3 ≤ i.val+1 by omega]

theorem signed :
    (∑ j∈outsideFour,outsideDelta j) ≤
      ((∑ j,tableCost (firstRow j)) + (∑ j,tableCost (otherRow j)) + Edge.late) *
      10^6 + 9199/1000 - 223761/100 - rebate := by
  have a := orderedTotal
  have b := residualTotal
  rw [residualSplit] at b
  rw [signedOutside]
  linarith only [a,b,Edge.edgeBound]

def amount := ((∑ j,tableCost (firstRow j)) + (∑ j,tableCost (otherRow j)) + Edge.late) * 10^6

theorem room (price : amount ≤ 3052411/1000 + rebate) :
    (∑ j∈outsideFour,outsideDelta j) ≤ 824 := by
  unfold amount at price
  linarith only [price,signed]

#print axioms signed
#print axioms room
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Contracted
