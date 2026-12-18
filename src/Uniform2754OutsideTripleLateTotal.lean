import Uniform2754OutsideTripleLateThree
import Uniform2754OutsideTripleEdgePrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Late
open Finset Contacts Batch Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096

def layers := univ.filter (fun j : Fin 44 => 32 ≤ j.val)

theorem cell (k : Fin 3) (n : ℕ) :
    (∑ j ∈ layers, occurrenceCost (deepAt j.val) k n) = occurrenceCost reachesLate k n := by
  have eq (a : Bucket n) (r : Ticket) :
      (∑ j ∈ layers,Masks.ind (deepAt j.val k n a r)) = Masks.ind (reachesLate k n a r) := by
    by_cases h : reachesLate k n a r
    · rw [show Masks.ind (reachesLate k n a r) = 1 from if_pos h]
      obtain ⟨j,hj,p⟩ := h
      have mem : j ∈ layers := mem_filter.mpr ⟨mem_univ _,hj⟩
      rw [sum_eq_single_of_mem j mem]
      · exact if_pos p
      intro i _ ne
      exact if_neg (fun d => ne (Fin.ext (firstUnique _ _ d.2 p.2)))
    rw [show Masks.ind (reachesLate k n a r) = 0 from if_neg h]
    exact sum_eq_zero fun i hi => if_neg fun d => h ⟨i,(mem_filter.mp hi).2,d⟩
  unfold occurrenceCost avg
  rw [←sum_div,sum_comm]
  apply congrArg (fun z : ℚ => z / (Fintype.card (Bucket n):ℚ))
  apply sum_congr rfl
  intro a _
  rw [←mul_sum,←sum_div,sum_comm]
  simp only [eq]

theorem pooled : Edge.late = smallBill (occurrenceCost reachesLate) := by
  unfold Edge.late
  rw [←sum_filter]
  unfold smallBill tableCost
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←mul_sum]
  exact congrArg (fun z => Load.commonPrice k i * z) (cell k (i.val+1))

theorem price (k : Fin 3) (n : ℕ) :
    occurrenceCost reachesLate k n ≤ factor n * (Load.unitCap k * guardOnly n) := by
  have h : occurrenceCost reachesLate k n ≤ factor n * occurrenceCost guardEvent k n := by
    rw [occurrenceCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
      (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),
      mul_left_comm (factor n),Paired.swapAvg,Paired.swapAvg
        (fun a r => Masks.ind (guardEvent k n a r)),←avgTimes (factor n)]
    exact mul_le_mul_of_nonneg_left (avgMono (three k n)) (Load.capPos _)
  exact h.trans (mul_le_mul_of_nonneg_left (pureGuard k n) (by unfold factor;positivity))

def bill : Rates := fun k i => factor (i.val+1) * (Load.unitCap k * guardOnly (i.val+1))
theorem numeric : tableCost bill * 10^6 ≤ 752821325122673823310018601648 := by decide +kernel
theorem checked : Edge.late * 10^6 ≤ 752821325122673823310018601648 := by
  rw [pooled]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by norm_num : (0:ℚ) ≤ 10^6)) numeric
  apply tableMono
  intro k i
  exact price k (i.val+1)
#print axioms checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Late
