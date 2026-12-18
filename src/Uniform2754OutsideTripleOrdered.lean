import Uniform2754OutsideTripleReturnCoarse
import Uniform2754OutsideTripleResidualGate
import Uniform2754OutsideTripleCalendar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000

def pointCap (j : Fin 44) (k : Fin 3) : ℚ :=
  if 1 ≤ j.val ∧ j.val ≤ 27 then ∑ s : Fin 3,
    if 6 ≤ k.val+j.val+far s ∧ 6 ≤ k.val+j.val+near s then Returns.coarse j.val k s else 0
  else 0

def pointRate (j : Fin 44) : Rates := fun k i =>
  ((i.val+1).descFactorial 3:ℚ) * (Load.unitCap k * pointCap j k)

theorem pointUpper (j : Fin 44) : tableCost (ordered j) ≤ tableCost (pointRate j) := by
  apply tableMono
  intro k i
  by_cases h : 3 ≤ i.val+1
  · by_cases t : inRange j
    · have tt : 1 ≤ j.val ∧ j.val ≤ 27 := t
      simp only [ordered,pointRate,pointCap,dif_pos h,if_pos t,if_pos tt]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      split
      · exact Returns.pin_coarse _ _ _ t.2
      rename_i bad
      have no (a : Bucket (i.val+1)) (r : Ticket) :
          ¬pins j.val k a r (s,firstThree h) :=
        fun e => bad ⟨originAge e.2.1,originAge e.2.2.2⟩
      simp [pinCost,no,Masks.ind,avgConst]
    have tt : ¬(1 ≤ j.val ∧ j.val ≤ 27) := t
    simp only [ordered,pointRate,pointCap,if_neg t,dif_pos h,if_neg tt,mul_zero,le_refl]
  simp only [ordered,pointRate,dif_neg h,Nat.descFactorial_of_lt (by omega : i.val+1<3),
    Nat.cast_zero,zero_mul,le_refl]

def pointTotal : Rates := fun k i =>
  ((i.val+1).descFactorial 3:ℚ) * (Load.unitCap k * ∑ j, pointCap j k)

theorem pointSum : totalOrdered ≤ tableCost pointTotal := by
  apply (sum_le_sum (s := univ) fun j _ => pointUpper j).trans_eq
  unfold tableCost pointRate pointTotal
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_sum]

theorem orderedNumeric : totalOrdered * 10^6 ≤ 136306 * 10^29 := by
  exact (mul_le_mul_of_nonneg_right pointSum (by norm_num : (0:ℚ) ≤ 10^6)).trans
    (by decide +kernel)

#print axioms orderedNumeric
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
