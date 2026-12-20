import Uniform2754ChainWarmProofTraceShadowBookCheck
import Uniform2754ChainWarmProofTraceShadowExact

namespace WarmCore.Intake.Shadow
open Proposal
set_option exponentiation.threshold 2048

theorem fraction16_den (first : Bool) (l j u t : ℕ) (hl : l ≤ 9) (hu : u ≤ l) (ht : t ≤ u) :
    0 < (fraction16 first l j u t).2 ∧ (fraction16 first l j u t).2 ≤ 2^476 := by
  let r : ℕ := if first then 255 else 1445
  have hr : 0 < r ∧ r ≤ 2025 := by unfold r; split <;> decide
  have h := den_size hr.2 hl (show u-t+t ≤ l by omega)
  have hp : 0 < den r l (u-t) t :=
    Nat.mul_pos (Nat.mul_pos hr.1 (pow_pos (Nat.mul_pos (by decide) hr.1) _))
      (pow_pos (by decide) _)
  unfold fraction16
  dsimp only
  split
  · exact ⟨hp, by change den r l (u-t) t ≤ _; omega⟩
  · exact ⟨Nat.mul_pos (by decide) hp, h⟩

def rates16 : Rates where
  get n l j u t :=
    let f := fraction16 (decide (n = 0)) l j u t
    (f.1 : ℚ) / f.2
  pos _ _ _ _ _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def cubes16 (n : ℕ) := data16 (decide (n = 0))

theorem rates16_cover : rates16.Covers cubes16 := by
  intro n _ l hl j hj u hu t ht
  let first := decide (n = 0)
  have h := check16_all first l hl
  simp only [check16, check16Block, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have e := h u (by omega) t (by omega) j hj
  have hd := fraction16_den first l j u t hl hu ht
  have he (v : ℕ) : slotAmount l j v = read16 l j v := by
    simp [slotAmount, arm, read16]
  unfold slotRate
  rw [he, Nat.cast_pow, Nat.cast_ofNat]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr e)
    (pow_nonneg (by decide : (0:ℚ) ≤ 2) _)).trans (amount_upper hd.1 hd.2)

#print axioms rates16_cover
end WarmCore.Intake.Shadow
