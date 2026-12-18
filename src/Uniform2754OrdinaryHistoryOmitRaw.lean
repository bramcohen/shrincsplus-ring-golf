import Uniform2754OrdinaryHistoryOmitRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {z : ℚ}

theorem rootsSum (H : Type) [Fintype H] [DecidableEq H] (hu : Width u) :
    (∑ K : Finset H,((u-1:ℕ):ℚ)^(Fintype.card H-K.card)) = (u:ℚ)^Fintype.card H := by
  have e : (∏ _ : H,((1:ℚ)+((u-1:ℕ):ℚ))) = (u:ℚ)^Fintype.card H := by
    rw [prod_const,card_univ]
    rcases hu with rfl|rfl|rfl <;> norm_num
  rw [←e,prod_add,←powerset_univ]
  apply sum_congr rfl
  intro K hK
  rw [prod_const_one,one_mul,prod_const,card_sdiff_of_subset (mem_powerset.mp hK),card_univ]

def rawKept (u k : ℕ) (d : Fin 4) (C : RowCost H) :=
  normalized u false (fun _ => keptRoll u k d C 7)

theorem omitRaw (hu : Width u) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) :
    Witness.maskedRaw u d (costRows u (limitedRow C)) ≤ rawKept u k d C + surcharge 7 k z := by
  unfold Witness.maskedRaw rawKept normalized numerator
  have pos : 0 < u := by rcases hu with rfl|rfl|rfl <;> decide
  have e : surcharge 7 k z =
      (∑ K : Finset H, ((u-1:ℕ):ℚ)^(Fintype.card H-K.card)*surcharge 7 k z)/(u:ℚ)^Fintype.card H := by
    rw [←sum_mul,rootsSum H hu]
    field_simp
  rw [e,←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply omitRoll hu hq k hz d C 7 le_rfl _ _ _ _ (rootsUnique K)
  intro j
  unfold rootGroup
  split <;> trivial

#print axioms omitRaw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
