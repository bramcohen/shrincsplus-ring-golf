import Uniform2754OutsideTripleOwnerPrefixCost
import Uniform2754OutsideTripleOwnerTail
import Uniform2754OutsideTripleOwnerValidity
import Uniform2754OutsideTripleInteriorSuffixRate
import Uniform2754OutsideTripleLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Keep
noncomputable section
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {n j m : ℕ} {k : Fin 3} {r : Ticket}

theorem saved (s : Sheet n j) (P : Bucket n → Prop) (h : ∀ a,P a → deepAt j k n a r) (m : ℕ) :
    mass (s.D.weight k r) (fun a => P a ∧ ∀ t∈s.T,repair t k n a r) =
    mass (fun a => s.D.weight k r a * Owner.suffix k m r a)
      (fun a => P a ∧ ∀ t∈s.T,repair t k n a r) := by
  apply sum_congr rfl
  intro a _
  split
  · rename_i u
    simp only [Owner.kept (m:=m) (h a u.1),mul_one]
  rfl

theorem after (s : Sheet n j) (endp : m ≤ 44) :
    s.D.After m k r (fun a => s.D.weight k r a * Owner.suffix k m r a) :=
  s.D.afterMul endp (s.D.supported k r) _ (fun _ => indNN _) Owner.suffixStable

theorem order (s : Sheet n j) (hj : j≤27) (hn : n≤28) (v : Names n) :
    mass (s.D.weight k r) (fun a => pins j k a r v ∧ ∀ t∈s.T,repair t k n a r) ≤
      s.D.factor s.T * ∑ a,s.D.weight k r a * (Owner.suffix k (j+10) r a * booked k j r v a) := by
  have ok (m) (hm : m ∈ three j v) : m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈s.T,t < m.u := by
    obtain ⟨h,e⟩ := admissible v hj m hm
    rw [e]
    exact ⟨h.2.1,by have := h.1;omega,s.pre⟩
  have endp : j+10 ≤ 44 := by omega
  have b := s.D.tailBound le_rfl endp (after (k:=k) (r:=r) s endp)
    s.T s.sorted s.pre hj hn (three j v) ok
  rw [saved s (fun a => pins j k a r v) (fun _ e => e.1.1) (j+10)]
  refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (s.D.factorNN _)))
  · apply sum_le_sum
    intro a _
    split
    · rename_i e
      rw [if_pos (And.intro e.1.1.1 e.2),weightedCost,fromPins hj e.1,mul_one]
    split
    · exact mul_nonneg ((after s endp).nn _) (indNN _)
    exact le_rfl
  intro a _
  rw [weightedCost,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (belowBooked v a) (after s endp |>.nn a)

theorem orderSum (hj : j≤27) (hn : n≤28) (v : Names n) :
    (∑ a,Masks.ind (pins j k a r v)) ≤
      ∑ a,multiplier j k r a * (Owner.suffix k (j+10) r a * booked k j r v a) := by
  obtain ⟨C,ok,tight⟩ := tightBook (n:=n) k r hj
  refine (collectSheets ok _ (fun _ e => e.1.1)).trans ((sum_le_sum fun s _ =>
    order s hj hn v).trans ?_)
  exact priceSum tight _ fun _ => mul_nonneg (indNN _) (indNN _)
end
noncomputable section
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
variable {n j : ℕ} {k : Fin 3} {r : Ticket}

theorem residualSum (hj : j≤27) (hn : n≤28) :
    (∑ a,Masks.ind (rest j k n a r)) ≤
      Narrow.multiplier n j * ∑ a : Bucket n,
        multiplier j k r a * (Owner.suffix k (min 44 (j+21)) r a * taken k r a) := by
  obtain ⟨C,ok,tight⟩ := tightBook (n:=n) k r hj
  let m := min 44 (j+21)
  let U : Bucket n → ℚ := Owner.suffix k m r
  have endp : m ≤ 44 := min_le_left _ _
  have each (s : Sheet n j) (hs : s ∈ C) :
      mass (s.D.weight k r) (fun a => rest j k n a r ∧ ∀ t∈s.T,repair t k n a r) ≤
      Narrow.multiplier n j * (s.D.factor s.T * ∑ a,s.D.weight k r a * (U a * taken k r a)) := by
    have e := s.D.scheduledSuffix _ (s.D.factorNN s.T) (s.D.supported k r) (tight s hs)
      U (fun _ => indNN _) Owner.suffixStable (Narrow.checked n j)
      (s.D.tailBound (by unfold m;omega : j+10 ≤ m) endp (after s endp)
        s.T s.sorted s.pre hj hn) s.pre hj hn
    rw [saved s (fun a => rest j k n a r) (fun _ e => e.1) m]
    rw [Narrow.root,mul_left_comm] at e
    simpa only [mul_assoc,U] using e
  refine (collectSheets ok _ (fun _ e => e.1)).trans ((sum_le_sum each).trans ?_)
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left (priceSum tight _ fun _ => mul_nonneg (indNN _) (indNN _))
  rw [←Narrow.root]
  exact (Narrow.checked n j).nn _ _ _

def pinValue (j : ℕ) (k : Fin 3) (v : Names n) :=
  interiorMean k n fun r => ∑ a,multiplier j k r a * (Owner.suffix k (j+10) r a * booked k j r v a)

def guardValue (j : ℕ) (k : Fin 3) (n : ℕ) :=
  interiorMean k n fun r => ∑ a : Bucket n,multiplier j k r a * (Owner.suffix k (min 44 (j+21)) r a * taken k r a)

theorem pinValueBound (hj : j≤27) (hn : n≤28) (v : Names n) :
    pinCost j k v ≤ pinValue j k v := by
  have eq : pinCost j k v = interiorMean k n (fun r => ∑ a,Masks.ind (pins j k a r v)) := by
    simp only [pinCost,interiorMean,avg,←mul_sum,←sum_div]
    rw [sum_comm]
  rw [eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun _ => orderSum hj hn v) (Load.capPos _)) (Nat.cast_nonneg _)

theorem guardValueBound (hj : j≤27) (hn : n≤28) :
    occurrenceCost (rest j) k n ≤ Narrow.multiplier n j * guardValue j k n := by
  rw [interiorSwap]
  unfold guardValue interiorMean
  rw [←mul_div_assoc,mul_left_comm (Narrow.multiplier n j),←avgTimes (Narrow.multiplier n j)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun r => ?_) (Load.capPos _)) (Nat.cast_nonneg _)
  simpa only [mass,Masks.ind] using residualSum (k:=k) (r:=r) hj hn
end
noncomputable section
open Finset Contacts Batch Tensor Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Keep
