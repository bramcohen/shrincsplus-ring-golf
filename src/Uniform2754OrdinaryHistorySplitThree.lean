import Uniform2754OrdinaryHistoryNamed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def rest (j : ℕ) : Occurrence := fun k n a r =>
  deepAt j k n a r ∧ ¬shape j 3 k n a r

theorem deepSplit (j : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    occurrenceCost (shape j 3) k n + occurrenceCost (rest j) k n := by
  unfold occurrenceCost
  rw [←avgPlus]
  apply congrArg avg
  funext a
  rw [←mul_add,←avgPlus]
  apply congrArg (fun y => Load.unitCap k * avg y)
  funext r
  by_cases h : shape j 3 k n a r
  · simp [Masks.ind,rest,h,h.1.1]
  simp [Masks.ind,rest,h]

def firstThree {n : ℕ} (h : 3 ≤ n) : Fin 3 ↪ Fin n :=
  ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt h⟩,fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)⟩

def inRange (j : Fin 44) := 1 ≤ j.val ∧ j.val ≤ 27

def ordered (j : Fin 44) : Rates := fun k i =>
  if h : 3 ≤ i.val+1 then
    if inRange j then
      ((i.val+1).descFactorial 3:ℚ) * ∑ s : Fin 3,pinCost j.val k (s,firstThree h)
    else 0
  else 0

def residual (j : Fin 44) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else
    if inRange j then occurrenceCost (rest j.val) k (i.val+1)
    else remaining j k i

theorem physicalBound (j : Fin 44) :
    tableCost (remaining j) ≤ tableCost (ordered j) + tableCost (residual j) := by
  rw [← tablePlus]
  apply tableMono
  intro k i
  unfold ordered residual
  by_cases h : 3 ≤ i.val+1
  · rw [dif_pos h,if_neg (show ¬i.val+1 ≤ 2 by omega)]
    by_cases z : inRange j
    · have nh : ¬ covers j := by unfold covers;unfold inRange at z;omega
      rw [if_pos z,if_pos z,remaining,if_neg (show ¬i.val+1 ≤ 2 by omega),if_neg nh,deepSplit]
      exact add_le_add (fixedThree _ _ _) le_rfl
    rw [if_neg z,if_neg z,zero_add]
  have l : i.val+1 ≤ 2 := by omega
  rw [dif_neg h,if_pos l,remaining,if_pos l,add_zero]

def totalOrdered := ∑ j : Fin 44,tableCost (ordered j)
def totalResidual := ∑ j : Fin 44,tableCost (residual j)

theorem wholePrice : tableCost otherLayers ≤ totalOrdered + totalResidual := by
  rw [remainingSum,totalOrdered,totalResidual,←sum_add_distrib]
  exact sum_le_sum (fun j _ => physicalBound j)

theorem priced26 (choose : Guide) {x y z : ℚ}
    (h : tableCost (keptLayers (bucketComputed choose) 26) ≤ x/10^6)
    (hp : totalOrdered ≤ y/10^6) (r : totalResidual ≤ z/10^6) :
    smallBill deepRate ≤ (x+(y+z)+123/1000)/10^6 := by
  apply retained26 choose h
  rw [add_div]
  exact wholePrice.trans (add_le_add hp r)

#print axioms wholePrice
#print axioms priced26
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
