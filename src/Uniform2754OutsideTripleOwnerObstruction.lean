import Uniform2754OutsideTripleOwnerFinal
import Uniform2754OutsideTripleInteriorCostFloor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Contracted
open Finset Contacts Batch Tensor Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000

theorem guardNN (j : ℕ) (k : Fin 3) (n : ℕ) : 0 ≤ guardValue j k n := by
  unfold guardValue interiorMean avg
  refine div_nonneg (mul_nonneg (Load.capPos _) (div_nonneg (sum_nonneg ?_)
    (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  intro r _
  exact sum_nonneg fun a _ => mul_nonneg
    (prod_nonneg fun _ _ => sum_nonneg fun _ _ => chargeNN _ _) (indNN _)

theorem survives (a : Bucket 10) (r : Ticket) :
    Masks.ind (headGuard 0 10 a r) ≤ multiplier 6 0 r a * taken 0 r a := by
  by_cases h : headGuard 0 10 a r
  · obtain ⟨i,d⟩ := h.2
    have g := (serves_iff 0 r a).mpr h.1
    rw [Masks.ind,if_pos h,taken,Masks.ind,if_pos g,mul_one]
    apply Finset.one_le_prod
    intro t _
    have e : chargeAt 0 r a t.val (some i) = 1 := by
      rw [chargeAt,Masks.ind,if_pos (d t.val t.isLt).2]
    exact e.ge.trans (single_le_sum (fun x _ => chargeNN _ x) (mem_univ _))
  rw [Masks.ind,if_neg h]
  exact mul_nonneg (prod_nonneg fun _ _ => sum_nonneg fun _ _ => chargeNN _ _) (indNN _)

theorem guardLower : occurrenceCost headGuard 0 10 ≤ guardValue 6 0 10 := by
  have e : occurrenceCost headGuard 0 10 =
      interiorMean 0 10 (fun r => ∑ a, Masks.ind (headGuard 0 10 a r)) := by
    simp only [occurrenceCost,interiorMean,avg,←mul_sum,←sum_div]
    rw [sum_comm]
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun r => sum_le_sum fun a _ => survives a r) (Load.capPos _)) (Nat.cast_nonneg _)

theorem cellLower : 2000 ≤ Load.commonPrice 0 9 * otherRow 6 0 9 := by
  have price : 0 ≤ Load.commonPrice 0 9 := by unfold Load.commonPrice Load.common; positivity
  have e : otherRow 6 0 9 = Narrow.multiplier 10 6 * guardValue 6 0 10 := by
    rw [otherRow,dif_pos (by unfold inRange;decide),dif_pos (by decide)]
    rfl
  rw [e,mul_left_comm,←Narrow.root]
  exact (droppingTooLarge (Narrow.checked 10 6)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left guardLower price)
      ((Narrow.checked 10 6).nn _ _ _))

theorem excessive : 2000000000 ≤ (∑ j,tableCost (otherRow j)) * 10^6 := by
  have nn (j : Fin 44) (k : Fin 3) (i : Fin 28) :
      0 ≤ Load.commonPrice k i * otherRow j k i := by
    apply mul_nonneg (by unfold Load.commonPrice Load.common;positivity)
    unfold otherRow
    split
    · split
      · rw [←Narrow.root]
        exact mul_nonneg ((Narrow.checked _ _).nn _ _ _) (guardNN _ _ _)
      exact le_rfl
    exact le_rfl
  have one : 2000 ≤ ∑ j,tableCost (otherRow j) := by
    unfold tableCost
    exact cellLower.trans ((single_le_sum (fun i _ => nn 6 0 i) (mem_univ 9)).trans
      ((single_le_sum (fun k _ => sum_nonneg fun i _ => nn 6 k i) (mem_univ 0)).trans
      (single_le_sum (fun j _ => sum_nonneg fun k _ => sum_nonneg fun i _ => nn j k i) (mem_univ 6))))
  linarith

#print axioms excessive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Contracted
