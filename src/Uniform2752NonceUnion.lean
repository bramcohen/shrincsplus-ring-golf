import Uniform2752ReaderPopulationGrid

/-! The exceptional maps are paid once. Each comparison on a good
fibre is priced over the entire tuple before any first-equality exclusions. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

variable {Z T : Type} [Fintype Z] [Fintype T]

theorem unionCount (event : Z → Prop) (test : T → Z → Prop)
    (cover : ∀ z, event z → ∃ t, test t z)
    (b : ℚ) (each : ∀ t, (∑ z, ind (test t z)) ≤ Fintype.card Z * b) :
    (∑ z, ind (event z)) ≤ Fintype.card Z * (Fintype.card T * b) := by
  have pw (z) : ind (event z) ≤ ∑ t, ind (test t z) := by
    by_cases e : event z
    · obtain ⟨t,h⟩ := cover z e
      have a := single_le_sum (f := fun i => ind (test i z))
        (fun i _ => ind_nn _) (mem_univ t)
      rw [ind_one e, ← ind_one h]
      exact a
    · rw [show ind (event z) = 0 by simp [ind,e]]
      exact sum_nonneg fun i _ => ind_nn _
  refine (sum_le_sum (s := univ) (fun z _ => pw z)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun t _ => each t)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm]
  <;> exact le_rfl

def testFee : ℚ := (2 * (131 * 2^121) + 1) / 2^4095 + (131 * 2^121) / 2^2042

theorem rare (bad : Z → Prop) (test : T → Z → Prop)
    (num : Fintype.card T ≤ 2^320)
    (cover : ∀ z, bad z → ∃ t, test t z)
    (each : ∀ t, (∑ z, ind (test t z)) ≤ Fintype.card Z * testFee) :
    (∑ z, ind (bad z)) ≤ (Fintype.card Z : ℚ) / 2^1500 := by
  refine (unionCount bad test cover testFee each).trans ?_
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hn : (Fintype.card T : ℚ) ≤ 2^320 := by exact_mod_cast num
  refine (mul_le_mul_of_nonneg_right hn (show 0 ≤ testFee by unfold testFee; positivity)).trans ?_
  norm_num [testFee]

theorem goodMap (rep : Z → Prop) (first : T → Z → Prop)
    (num : Fintype.card T ≤ 119808)
    (cover : ∀ z, rep z → ∃ t, first t z)
    (each : ∀ t, (∑ z, ind (first t z)) ≤ Fintype.card Z * Short2755.Windows.floorQ) :
    (∑ z, ind (rep z)) ≤ Fintype.card Z * (119808 * Short2755.Windows.floorQ : ℚ) := by
  refine (unionCount rep first cover _ each).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by unfold Short2755.Windows.floorQ; positivity)
  exact_mod_cast num

theorem menuCounts :
    8 * 16 * (2 * Nat.choose 25 2 + 4 * Nat.choose 5 2) = 81920 ∧
    8 * 32 * (2 * Nat.choose 17 2 + 2 * (Nat.choose 5 2 + Nat.choose 4 2)) = 77824 ∧
    8 * 64 * (2 * Nat.choose 15 2 + 4 * Nat.choose 4 2) = 119808 ∧
    2^37 * 384 * 300 * 8 * (131 * 2^121)^2 < (2^320 : ℕ) := by
  decide +kernel

#print axioms unionCount
#print axioms rare
#print axioms goodMap
#print axioms menuCounts
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
