import Uniform2754ChainWarmProofTraceShadowSchedule

namespace WarmCore.Intake.Shadow
open Finset

variable {σ : Type}

/-- Lane r in (1+4X)^C (1+2X)^(c-C) (1+ρX)^d. -/
def headLane (c C : ℕ) (ρ : ℚ) (d r : ℕ) :=
  ∑ h ∈ range (C+1), ∑ t ∈ range (c-C+1), headEntry c C h t ρ d r

private theorem plane_cell (N D v c C : ℕ) (hD : D ≤ N) (ρ : ℚ) (r : ℕ) (A : ℕ → ℚ) :
    (∑ h ∈ range (C+1), ∑ t ∈ range (c-C+1), ∑ d ∈ range (N+1),
      if c+d+v = D+v then A d * headEntry c C h t ρ d r else 0) =
      if c ≤ D then A (D-c) * headLane c C ρ (D-c) r else 0 := by
  by_cases hc : c ≤ D
  · have eq (d : ℕ) : c+d+v = D+v ↔ D-c = d := by omega
    have hd : D-c ∈ range (N+1) := mem_range.mpr (by omega)
    simp only [if_pos hc, eq, sum_ite_eq, if_pos hd, headLane, mul_sum]
  · have eq (d : ℕ) : c+d ≠ D := by omega
    simp [hc, eq]

def denseHead (src : ℕ → ℕ → σ) (ρ : ℚ) (K : σ → ℕ → ℚ) (D r : ℕ) :=
  ∑ c ∈ range (min D 9+1), ∑ C ∈ range (min c 1+1),
    K (src c C) (D-c) * headLane c C ρ (D-c) r

theorem plane_dense (N base : ℕ) (src : ℕ → ℕ → σ) (ρ : ℚ) (K : σ → ℕ → ℚ)
    (D v r : ℕ) (hD : base+D ≤ N) (hz : ∀ c C d, 9 < c → K (src c C) d = 0) :
    agePlane N base src ρ K (D+v) v r = denseHead src ρ K D r := by
  unfold agePlane denseHead
  simp only [plane_cell N D v _ _ (show D ≤ N by omega)]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (show min D 9+1 ≤ N-base+1 by omega)) ?_)
  · apply sum_congr rfl
    intro c hc
    simp only [mem_range] at hc
    simp only [if_pos (show c ≤ D by omega)]
  · intro c _ hc
    simp only [mem_range] at hc
    by_cases h : c ≤ D
    · simp [hz c _ _ (by omega)]
    · simp [h]

theorem plane_single (N base : ℕ) (src : ℕ → ℕ → σ) (ρ : ℚ) (K : σ → ℕ → ℚ)
    (D v r : ℕ) (hD : base+D ≤ N) (hz : ∀ c C d, C ≠ 0 ∨ d ≠ 0 → K (src c C) d = 0) :
    agePlane N base src ρ K (D+v) v r = K (src D 0) 0 * headLane D 0 ρ 0 r := by
  unfold agePlane
  simp only [plane_cell N D v _ _ (show D ≤ N by omega)]
  rw [sum_eq_single_of_mem D (mem_range.mpr (by omega)) (by
    intro c _ hc
    by_cases h : c ≤ D
    · simp [hz c _ _ (Or.inr (show D-c ≠ 0 by omega))]
    · simp [h])]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (by
    intro C _ hC
    simp [hz D C _ (Or.inl hC)])]
  simp

#print axioms plane_dense
#print axioms plane_single
end WarmCore.Intake.Shadow
