import Uniform2754ChainWarmProofTraceShadowStart

namespace WarmCore.Intake.Shadow
open Finset

/-- The stages of the dense word layout, with the root at stage zero. -/
def stored (s k i g c F G C d : ℕ) : Prop :=
  k+i+g+c+d ≤ 28 ∧ (s ≠ 0 → k+i ≤ 9) ∧ F ≤ min i 1 ∧ G ≤ min g 1 ∧ C ≤ min c 1 ∧
  (s = 0 → g = 0 ∧ F = 0) ∧ (s ≤ 1 → c = 0 ∧ G = 0) ∧
  (2 ≤ s → g ≤ 9) ∧ (s ≤ 2 → d = 0 ∧ C = 0) ∧ (3 ≤ s → c ≤ 9)

instance (s k i g c F G C d : ℕ) : Decidable (stored s k i g c F G C d) := by
  unfold stored
  infer_instance

variable {σ : Type} {size : σ → ℕ} {x : σ}
    (cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)
    (hc : ∀ k i g c F G C, size (cell k i g c F G C) = k+i+g+c)
    (s k i g c F G C : ℕ) (hx : size x = k+i+g+c) (hl : k+i ≤ 9)
    (hf : F ≤ 1) (hg : G ≤ min g 1) (hC : C ≤ min c 1)
    {ρ : ℚ} (hρ : 1 ≤ ρ)
    (K : σ → ℕ → ℚ) (D : Sheet)
    (hz : ∀ k i g c F G C d, ¬ stored s k i g c F G C d → K (cell k i g c F G C) d = 0)

include hl hf hg hC hz

theorem omitted (u : ℕ) (hu : k+i+g+c+u ≤ 28)
    (out : ¬ stored (s+1) k i g c F G C u) :
    (transition cell hc 28 (k+i) g c G C hx hρ (slotRate (k+i) (armIndex (k+i) k F) D)
      (slotRate_nonneg _ _ _)).nextK 28 K u = 0 := by
  rw [next_transition hρ cell hc _ _ _ _ _ _ _ (by omega)]
  apply sum_eq_zero
  intro n hn
  apply sum_eq_zero
  intro t ht
  apply sum_eq_zero
  intro h hh
  simp only [mem_range] at hn ht hh
  by_cases hp : F = 1 ∧ i = 0
  · obtain ⟨rfl,rfl⟩ := hp
    have eq : slotAmount k (k+1+k) (D n t) = 0 := by
      rw [slotAmount, if_neg (by omega), Nat.add_sub_cancel_left, arm]
      simp
    rw [slotRate, Nat.add_zero, armIndex, if_pos rfl, eq, Nat.cast_zero, zero_div,
      mul_zero, mul_zero]
  by_cases he : s ≤ 1 ∧ u ≠ 0
  · have hz' (b B d : ℕ) (hbd : b ≠ 0 ∨ B ≠ 0 ∨ d ≠ 0) :
        K (cell (k+i-n) g (c+t) b G (C+h) B) d = 0 := by
      apply hz
      unfold stored
      omega
    rw [early_age _ _ _ _ hz' _ _ _, if_neg he.2, zero_mul]
  rw [ageY_zero _ _ _ _ _ _ _ (by
    intro b B d
    apply hz
    unfold stored at out ⊢
    omega), zero_mul]

#print axioms omitted
end WarmCore.Intake.Shadow
