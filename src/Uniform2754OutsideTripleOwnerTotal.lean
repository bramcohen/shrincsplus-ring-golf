import Uniform2754OutsideTripleOwnerBook
import Uniform2754OutsideTripleLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000
variable {n j : ℕ} {k : Fin 3}

structure Book (n j : ℕ) (k : Fin 3) where
  C : Ticket → Finset (Sheet n j)
  all : ∀ r, covers k r (C r)

theorem hasBook (n : ℕ) (k : Fin 3) (hj : j≤27) : Nonempty (Book n j k) := by
  choose f h using fun r => finiteBook (n:=n) k r hj
  exact ⟨⟨f,h⟩⟩

namespace Book
variable (B : Book n j k)

def pinPrice (v : Names n) :=
  interiorMean k n fun r => ∑ s∈B.C r,s.orderPrice k r v

theorem pinsLe (hj : j≤27) (hn : n≤28) (v : Names n) : pinCost j k v ≤ B.pinPrice v := by
  have eq : pinCost j k v = interiorMean k n (fun r => ∑ a,Masks.ind (pins j k a r v)) := by
    simp only [pinCost,interiorMean,avg,←mul_sum,←sum_div]
    rw [sum_comm]
  rw [eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun r => orders (B.all r) hj hn v) (Load.capPos _)) (Nat.cast_nonneg _)

def Quotes := ∀ r, ∀ s ∈ B.C r, s.Quote k r

def restPrice (Q : B.Quotes) :=
  interiorMean k n fun r => ∑ s∈(B.C r).attach,(Q r s.val s.property).price

theorem restLe (hj : j≤27) (hn : n≤28) (Q : B.Quotes) :
    occurrenceCost (rest j) k n ≤ B.restPrice Q := by
  rw [interiorSwap]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun r => ?_) (Load.capPos _)) (Nat.cast_nonneg _)
  simpa only [mass,Masks.ind] using residuals (B.all r) hj hn (Q r)
end Book

def Pages := ∀ j : Fin 44, inRange j → ∀ k : Fin 3, ∀ i : Fin 28,
  4 ≤ i.val+1 → Book (i.val+1) j.val k

def Quotes (B : Pages) := ∀ j h k i e, (B j h k i e).Quotes

def firstRow (B : Pages) (j : Fin 44) : Rates := fun k i =>
  if h : inRange j then if e : 4 ≤ i.val+1 then
    ((i.val+1).descFactorial 3:ℚ) * ∑ s : Fin 3,(B j h k i e).pinPrice (s,firstThree (by omega))
    else 0 else 0

def otherRow (B : Pages) (Q : Quotes B) (j : Fin 44) : Rates := fun k i =>
  if h : inRange j then if e : 4 ≤ i.val+1 then (B j h k i e).restPrice (Q j h k i e)
    else 0 else 0

theorem orderedTotal (B : Pages) :
    totalOrdered ≤ ∑ j,tableCost (firstRow B j) := by
  apply sum_le_sum
  intro j _
  apply tableMono
  intro k i
  by_cases h : inRange j
  · by_cases e : 4 ≤ i.val+1
    · simp only [ordered,firstRow,dif_pos h,dif_pos e,if_pos h,dif_pos (show 3 ≤ i.val+1 by omega)]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        (B j h k i e).pinsLe h.2 (by omega) _) (Nat.cast_nonneg _)
    rw [Age.inactive (by intro a;exact e a.2.2),firstRow,dif_pos h,dif_neg e]
  rw [Age.inactive (by intro a;exact h a.1),firstRow,dif_neg h]

theorem residualTotal (B : Pages) (Q : Quotes B) :
    totalResidual ≤ (∑ j, tableCost (otherRow B Q j)) + outsideEdge := by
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
      exact (B j inside k i large).restLe inside.2 (by omega) (Q j inside k i large)
    simp only [residual,otherRow,edgeRow,inside,large,no,false_and,if_false,if_true,dif_pos,add_zero]
    split
    · exact le_rfl
    exact interiorTiny (inside.2.trans (by decide)) (by omega) k
  have edgeIff : edge j ↔ ¬Ordinary2754.covers j := by
    unfold edge Ordinary2754.covers; unfold inRange at inside; omega
  by_cases small : i.val+1 ≤ 2
  · simp [residual,otherRow,edgeRow,small,inside,show ¬3 ≤ i.val+1 by omega]
  simp [residual,otherRow,edgeRow,remaining,inside,small,edgeIff,show 3 ≤ i.val+1 by omega]

theorem signed (B : Pages) (Q : Quotes B) :
    (∑ j∈outsideFour,outsideDelta j) ≤
      ((∑ j,tableCost (firstRow B j)) + (∑ j,tableCost (otherRow B Q j)) + Edge.late) *
      10^6 + 9199/1000 - 223761/100 - rebate := by
  have a := orderedTotal B
  have b := residualTotal B Q
  rw [residualSplit] at b
  rw [signedOutside]
  linarith only [a,b,Edge.edgeBound]

#print axioms signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
