import Uniform2752PlayerPathReal

/-! Combine the preimage and distinct-input exceptions of NonceRisk
§4.2 across every packed place and both choices of fixed side values.
The bound is for the common exception, before projecting by place. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def alphabet : ℚ := 131 * 2^121
def preCost : ℚ := alphabet / 2^4095
def pairCost : ℚ := alphabet / 2^2042 + 1 / 2^2048

theorem exception_rate :
    (2:ℚ)^320 * (preCost + preCost + pairCost) ≤ 1 / 2^1500 := by
  decide +kernel

theorem comparison_count {P S B D L : Type} [Fintype P] [Fintype S] [Fintype B]
    [Fintype D] [Fintype L] (places : Fintype.card P ≤ 2^37)
    (sites : Fintype.card S ≤ 384) (pairs : Fintype.card B ≤ 300)
    (degrees : Fintype.card D ≤ 8) (labels : Fintype.card L ≤ 131 * 2^121) :
    Fintype.card (P × S × B × D × L × L) ≤ 2^320 := by
  simp only [Fintype.card_prod]
  exact (Nat.mul_le_mul places (Nat.mul_le_mul sites (Nat.mul_le_mul pairs
    (Nat.mul_le_mul degrees (Nat.mul_le_mul labels labels))))).trans (by decide +kernel)

variable {Z C : Type} [Fintype Z] [Fintype C]

theorem exception_total (bad : Z → Prop) (left right both : C → Z → Prop)
    (count : Fintype.card C ≤ 2^320)
    (cover : ∀ z, bad z → ∃ c, left c z ∨ right c z ∨ both c z)
    (hl : ∀ c, (∑ z, ind (left c z)) ≤ Fintype.card Z * preCost)
    (hr : ∀ c, (∑ z, ind (right c z)) ≤ Fintype.card Z * preCost)
    (hb : ∀ c, (∑ z, ind (both c z)) ≤ Fintype.card Z * pairCost) :
    (∑ z, ind (bad z)) ≤ (Fintype.card Z : ℚ) / 2^1500 := by
  let cost := fun c z => ind (left c z) + ind (right c z) + ind (both c z)
  have nn (c z) : 0 ≤ cost c z := add_nonneg (add_nonneg (ind_nn _) (ind_nn _)) (ind_nn _)
  have pw (z : Z) : ind (bad z) ≤ ∑ c, cost c z := by
    by_cases h : bad z
    · obtain ⟨c,hc⟩ := cover z h
      refine le_trans ?_ (single_le_sum (f := fun c => cost c z)
        (fun c _ => nn c z) (mem_univ c))
      unfold cost ind
      rw [if_pos h]
      rcases hc with l | r | b
      · rw [if_pos l]
        split_ifs <;> norm_num
      · rw [if_pos r]
        split_ifs <;> norm_num
      · rw [if_pos b]
        split_ifs <;> norm_num
    · rw [show ind (bad z) = 0 by simp [ind,h]]
      exact sum_nonneg fun c _ => nn c z
  have each (c : C) :
      (∑ z, cost c z) ≤ Fintype.card Z * (preCost + preCost + pairCost) := by
    unfold cost
    rw [sum_add_distrib, sum_add_distrib, mul_add, mul_add]
    exact add_le_add (add_le_add (hl c) (hr c)) (hb c)
  refine (sum_le_sum (s := univ) fun z _ => pw z).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun c _ => each c).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm]
  have size : (Fintype.card C : ℚ) ≤ 2^320 := by exact_mod_cast count
  have pos : 0 ≤ preCost + preCost + pairCost := by decide +kernel
  have rate := (mul_le_mul_of_nonneg_right size pos).trans exception_rate
  exact (mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
