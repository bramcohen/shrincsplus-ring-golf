import Uniform2754OutsideTripleTensorCell
import Uniform2754OutsideTripleMajorGate
import Uniform2754OutsideTripleBalance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

def due (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  Load.commonPrice k i * remaining j k i * 10^6

def unpaid (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  if i.val+1 < Major.threshold k.val j.val ∨ (k.val+j.val=2 ∧ i=17) then 0 else due j k i

def bill (j : Fin 44) (k : Fin 3) (i : Fin 28) : ℚ :=
  if k.val+j.val=2 ∧ i=17 then ceilCell k else 0

theorem invoice (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    due j k i ≤ unpaid j k i + bill j k i := by
  unfold unpaid bill
  by_cases e : k.val+j.val=2 ∧ i=17
  · rw [if_pos e,if_pos (Or.inr e),zero_add]
    obtain ⟨s,rfl⟩ := e
    have a : ¬ covers j := by unfold covers; omega
    simp only [due,remaining,show ¬(17:Fin 28).val+1 ≤ 2 by decide,if_neg a,if_false]
    exact paid18 k j.val s
  rw [if_neg e,add_zero]
  split
  · rename_i h
    have z := Major.zero (h.resolve_right e)
    simp [due,remaining,z]
  exact le_rfl

theorem pooled :
    tableCost otherLayers * 10^6 ≤
      (∑ j, ∑ k, ∑ i, unpaid j k i) + 2684/10^10 := by
  have h : (∑ j, ∑ k, ∑ i, bill j k i) = 2684/10^10 := by
    have e (j : Fin 44) (k : Fin 3) :
        (∑ i,bill j k i) = if k.val+j.val=2 then ceilCell k else 0 := by
      by_cases t : k.val+j.val=2 <;> simp [bill,t]
    simp_rw [e]
    decide +kernel
  rw [remainingSum,←h,←sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro j _
  rw [tableCost,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [sum_mul,←sum_add_distrib]
  exact sum_le_sum fun i _ => invoice j k i

#print axioms pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
