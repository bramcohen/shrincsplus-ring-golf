import Alias29ContactsPay
import Alias29BlockSum
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 9000

variable {X : Type} {S : Finset X} {p : X → ℕ → ℚ} {M : ℚ} {F : Next} {s : Count}
  (upper : ∀ j, j≤65 → ∑ x ∈ S, p x j ≤ M*F s j)
include upper
theorem linearOp (b k r h t n : ℕ) (flags : ℕ → Prop) :
    (∑ x ∈ S, ordinaryPay b k r (fun _ => p x) s h t n flags) ≤
      M*ordinaryPay b k r F s h t n flags := by
  by_cases a : t≥7
  · simp only [ordinaryPay,if_pos a]
    exact upper 0 (by decide)
  by_cases l : k=0
  · simp only [ordinaryPay,if_neg a,if_pos l,←mul_sum]
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (upper 0 (by decide)) (by positivity)
  simp only [ordinaryPay,if_neg a,if_neg l,regular,Frame.gridPay,laneUnit]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  have u : laneIndex k r h t s.k j ≤ 65 := by
    rw [laneIndex];split
    · decide
    exact min_le_left .. 
  rw [←mul_sum,←sum_div,mul_left_comm M,←mul_div_assoc M]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (upper _ u) ?_) ?_ <;> positivity

theorem linearXp (b k t n : ℕ) (flags : ℕ → Prop) :
    (∑ x ∈ S, extraPay b k (fun _ => p x) s t n flags) ≤
      M*extraPay b k F s t n flags := by
  by_cases a : t≥7 ∨ k=0
  · simp [extraPay,a]
  by_cases l : s.k=0
  · simp [extraPay,a,extra,Frame.slotPay,markUnit,l]
  simp only [extraPay,if_neg a,extra,Frame.slotPay,markUnit,if_neg l]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : flags j
  · simp only [if_pos h,←mul_sum,←sum_div]
    rw [mul_left_comm M,←mul_div_assoc M]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (upper 0 (by decide)) ?_) ?_ <;> positivity
  simp [h]

omit upper in
theorem aggregate {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
    {b u r : ℕ} (o : Overlay b g) (hu : Width u) (hb : b<11) (hq : Fintype.card H ≤ 28)
    {tag : ℕ → ℕ → Bool} (ht : validTag o.count.k tag) :
    (∑ a : Frame g, a.selection b u o *
      ((16*(radix b:ℚ))^Fintype.card a.Rest / 16^Fintype.card H) *
      Frame.combo b (a.atoms (starts u b)) true
        (Mode.together o a tag (ordinaryPay b o.count.k r F) (extraPay b o.count.k F))) /
      (radix b:ℚ)^Fintype.card H =
    blockSum u b (Fintype.card H) o.count tag F r := by
  rw [sum_div,← combineBlock o tag F r hu hb hq ht]
  apply sum_congr rfl
  intro a _
  have nz : (0:ℚ) < radix b := by exact_mod_cast (Paths.limits b).1
  have k : Fintype.card a.Act = a.active.card := Fintype.card_coe _
  rw [a.cardEq,←k,pow_add,pow_add,mul_pow,mul_pow]
  field_simp

#print axioms linearOp
#print axioms linearXp
#print axioms aggregate
end
end Short2755.Primary.RootGame.Alias29.Reentry
