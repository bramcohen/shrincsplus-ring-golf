import Uniform2752LargeFirstHistoryPool

/-! RetainedContact2752 §§2–3. Compare multiplicities before pricing.
This formulation works when a history has zero price. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem counted_histories {I H J : Type} [Fintype H] [Fintype J] [Nonempty J]
    (D : Finset I) (fits : I → J → H → Prop)
    (weight bill : I → ℚ) (price : H → ℚ) (scale volume : ℚ)
    (scale0 : 0 ≤ scale) (volume0 : 0 < volume) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (localBill : ∀ i ∈ D, ∀ a, bill i * volume ≤ scale * ∑ x with fits i a x, (1 : ℚ))
    (budget : ∀ x, (∑ i ∈ D, weight i * ((univ.filter fun a => fits i a x).card : ℚ)) ≤
      (Fintype.card J : ℚ) * volume * price x) :
    (∑ i ∈ D, weight i * bill i) ≤ scale * ∑ x, price x := by
  have card0 : 0 < (Fintype.card J : ℚ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ (mul_pos card0 volume0)
  calc
    _ = ∑ i ∈ D, ∑ _ : J, weight i * (bill i * volume) := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      rw [← mul_sum]
      simp_rw [← mul_assoc (weight _) _ volume]
      rw [← sum_mul]
      ring
    _ ≤ ∑ i ∈ D, ∑ a : J, weight i * (scale * ∑ x with fits i a x, (1 : ℚ)) :=
      sum_le_sum fun i hi => sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (localBill i hi a) (weight0 i hi)
    _ = scale * ∑ x, ∑ i ∈ D, weight i * ((univ.filter fun a => fits i a x).card : ℚ) := by
      conv_rhs => rw [sum_comm,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [← mul_sum]
      rw [mul_left_comm]
      apply congrArg (scale * ·)
      apply congrArg (weight i * ·)
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ scale * ∑ x, (Fintype.card J : ℚ) * volume * price x :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => budget x) scale0
    _ = _ := by rw [← mul_sum,mul_left_comm]

#print axioms counted_histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
