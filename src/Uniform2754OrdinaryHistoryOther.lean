import Uniform2754OrdinaryHistoryOmitWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000

/-- In hundredths of a micro-G, with zero-based indices. -/
def remainderUnits : ℕ → ℚ
  | 0 => 100
  | 1 => 1
  | 2 => 1
  | 3 => 35
  | 4 => 512
  | 5 => 4559
  | 6 => 12245
  | 7 => 15472
  | 8 => 14898
  | 9 => 10482
  | 10 => 11465
  | 11 => 10751
  | 12 => 9407
  | 13 => 4975
  | 14 => 5378
  | 15 => 4610
  | 16 => 4929
  | 17 => 2934
  | 18 => 3363
  | 19 => 3556
  | 20 => 3874
  | 21 => 2231
  | 22 => 2559
  | 23 => 2630
  | 24 => 3365
  | 25 => 2167
  | 26 => 2541
  | 27 => 2421
  | 32 => 27100
  | 33 => 11800
  | 34 => 6600
  | 35 => 5700
  | 36 => 10500
  | 37 => 2700
  | 38 => 2000
  | 39 => 2500
  | 40 => 9000
  | 41 => 2100
  | 42 => 1500
  | 43 => 800
  | _ => 0

theorem unitSum : (∑ j : Fin 44,remainderUnits j.val) = 223761 := by decide +kernel

def remaining (j : Fin 44) : Rates :=
  fun k i => if i.val+1 ≤ 2 then 0 else
    if covers j then 0 else occurrenceCost (deepAt j.val) k (i.val+1)

theorem remainingSum :
    tableCost otherLayers = ∑ j : Fin 44, tableCost (remaining j) := by
  have e (k : Fin 3) (i : Fin 28) : otherLayers k i = ∑ j : Fin 44,remaining j k i := by
    by_cases h : i.val+1 ≤ 2 <;> simp only [remaining,otherLayers,h,ite_true,ite_false,sum_const_zero]
  unfold tableCost
  simp_rw [e,mul_sum]
  rw [sum_comm (f:=fun j k => ∑ i : Fin 28, Load.commonPrice k i * remaining j k i)]
  exact sum_congr rfl fun _ _ => sum_comm

def otherExcess (j : Fin 44) := max 0 (tableCost (remaining j) - remainderUnits j.val/10^8)

theorem otherEstimate :
    tableCost otherLayers ≤ 223761/10^8 + ∑ j : Fin 44,otherExcess j := by
  rw [remainingSum,←unitSum,sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [add_comm]
  exact sub_le_iff_le_add.mp (le_max_right ..)

theorem coveredZero (j : Fin 44) (h : covers j) :
    tableCost (remaining j) = 0 := by simp [remaining,tableCost,h]

theorem estimated26 (choose : Guide) {x y : ℚ}
    (new : tableCost (keptLayers (bucketComputed choose) 26) ≤ x/10^6)
    (rest : (∑ j : Fin 44,otherExcess j) ≤ y/10^6) :
    smallBill deepRate ≤ (x+y+2237733/1000)/10^6 := by
  have h := retained26 choose (x:=x) (y:=223761/100+y) new
    (by linarith only [otherEstimate,rest])
  linarith only [h]

#print axioms unitSum
#print axioms otherEstimate
#print axioms estimated26
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
