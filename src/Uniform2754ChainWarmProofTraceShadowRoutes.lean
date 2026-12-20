import Uniform2754ChainWarmProofTraceShadowSchedule

namespace WarmCore.Intake.Shadow
open Finset

variable {σ : Type} {size : σ → ℕ} {x : σ}

theorem ageY_zero (N base : ℕ) (src : ℕ → ℕ → σ) (ρ : ℚ) (K : σ → ℕ → ℚ)
    (U m : ℕ) (hz : ∀ c C d, K (src c C) d = 0) :
    ageY N base src ρ K U m = 0 := by
  simp [ageY, agePlane, hz]

/-- At stages two through five all nonempty source pages have k+i ≤ 9,
g ≤ 9 and G ≤ min g 1. -/
def onPage (k i g G : ℕ) : Prop := k+i ≤ 9 ∧ g ≤ 9 ∧ G ≤ min g 1

instance (k i g G : ℕ) : Decidable (onPage k i g G) := by
  unfold onPage
  infer_instance

def fees (l i g F G : ℕ) (rate : ℕ → ℕ → ℚ)
    (Y : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (u : ℕ) :=
  ∑ n ∈ range (l+1), ∑ t ∈ range (n+1), ∑ h ∈ range (min t 1+1),
    if onPage (l-n) i (g+t) (G+h) ∧ feedWeight g G t h ≠ 0 then
      Y (l-n) i (g+t) F (G+h) (n-t+u) (n-t) *
        ((feedWeight g G t h : ℚ) * rate n t)
    else 0

/-- Charge only retained routes. Each use of a checkpoint is in its
triangular page, with m ≤ min (9-k) U and U ≤ N-k-i-g. -/
theorem next_le_fees
    (cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)
    (hc : ∀ k i g c F G C, size (cell k i g c F G C) = k+i+g+c)
    (N l i g F G : ℕ) (hx : size x = l+i+g) (hl : l ≤ 9) (hF : F ≤ min i 1)
    {ρ : ℚ} (hρ : 1 ≤ ρ) (rate : ℕ → ℕ → ℚ) (hr : ∀ n t, 0 ≤ rate n t)
    (K : σ → ℕ → ℚ) (u : ℕ) (hu : l+i+g+u ≤ N)
    (hz : ∀ k i g F G, ¬ onPage k i g G → ∀ c C d, K (cell k i g c F G C) d = 0)
    (Y : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (hy : ∀ k i g F G U m, onPage k i g G → F ≤ min i 1 →
      k+i+g+U ≤ N → m ≤ min (9-k) U →
      ageY N (k+i+g) (fun c C => cell k i g c F G C) ρ K U m ≤ Y k i g F G U m) :
    (transition cell hc N l i g F G hx hρ rate hr).nextK N K u ≤ fees l i g F G rate Y u := by
  rw [next_transition hρ cell hc N l i g F G hx (by omega), fees]
  apply sum_le_sum
  intro n hn
  apply sum_le_sum
  intro t ht
  apply sum_le_sum
  intro h _
  simp only [mem_range] at hn ht
  by_cases hp : onPage (l-n) i (g+t) (G+h)
  · by_cases hw : feedWeight g G t h = 0
    · simp [hw]
    rw [if_pos ⟨hp, hw⟩]
    exact mul_le_mul_of_nonneg_right (hy _ _ _ _ _ _ _ hp hF (by omega) (by omega))
      (mul_nonneg (Nat.cast_nonneg _) (hr _ _))
  · rw [if_neg (fun he => hp he.1), ageY_zero _ _ _ _ _ _ _ (hz _ _ _ _ _ hp), zero_mul]

#print axioms next_le_fees
end WarmCore.Intake.Shadow
