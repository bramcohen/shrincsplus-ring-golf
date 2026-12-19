import Mathlib
/-!
Root-partner excess of a block with `j` available sites on one side (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`rootSum c j = 1 + c + ... + c^j`, `rootKappa c lam j = rootSum c j / lam^j` (the root block excess per side against the budget `lam^j`).
`rootSum_mul` : `rootSum c j * (c - 1) = c^(j+1) - 1`;  `rootSum_one`, `rootSum_two` : closed forms for `j = 1, 2`;
`rootKappa_one`, `rootKappa_two` : `(1 + c)/lam`, `(1 + c + c^2)/lam^2`;
`rootKappa_le_geom` : `1 < c`, `0 < lam` gives `rootKappa c lam j <= c/(c-1) * (c/lam)^j`;
`rootKappa_le_of_le` : additionally `c <= lam` gives `rootKappa c lam j <= c/(c-1)`  (the long-block bound);
`rootKappa_le_small` : `0 <= c <= 1`, `0 < lam` gives `rootKappa c lam j <= (j+1)/lam^j`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section

def rootSum (c : ℚ) (j : ℕ) : ℚ := ∑ i ∈ range (j + 1), c ^ i

def rootKappa (c lam : ℚ) (j : ℕ) : ℚ := rootSum c j / lam ^ j

theorem rootSum_mul (c : ℚ) (j : ℕ) : rootSum c j * (c - 1) = c ^ (j + 1) - 1 :=
  geom_sum_mul c (j + 1)

theorem rootSum_nonneg {c : ℚ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ rootSum c j :=
  Finset.sum_nonneg (fun i _ => pow_nonneg hc i)

theorem rootSum_one (c : ℚ) : rootSum c 1 = 1 + c := by
  unfold rootSum
  simp [Finset.sum_range_succ] <;> ring

theorem rootSum_two (c : ℚ) : rootSum c 2 = 1 + c + c ^ 2 := by
  unfold rootSum
  simp [Finset.sum_range_succ] <;> ring

theorem rootKappa_one (c lam : ℚ) : rootKappa c lam 1 = (1 + c) / lam := by
  unfold rootKappa
  rw [rootSum_one, pow_one]

theorem rootKappa_two (c lam : ℚ) : rootKappa c lam 2 = (1 + c + c ^ 2) / lam ^ 2 := by
  unfold rootKappa
  rw [rootSum_two]

theorem rootKappa_le_geom {c lam : ℚ} (hc : 1 < c) (hl : 0 < lam) (j : ℕ) :
    rootKappa c lam j ≤ c / (c - 1) * (c / lam) ^ j := by
  have hc1 : 0 < c - 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hlne : lam ≠ 0 := hl.ne'
  have hcne : c - 1 ≠ 0 := hc1.ne'
  have h1 : rootSum c j ≤ c ^ (j + 1) / (c - 1) := by
    rw [le_div_iff₀ hc1, rootSum_mul]
    linarith
  calc rootKappa c lam j = rootSum c j / lam ^ j := rfl
    _ ≤ c ^ (j + 1) / (c - 1) / lam ^ j := by gcongr
    _ = c / (c - 1) * (c / lam) ^ j := by
      rw [div_pow]
      field_simp
      ring

theorem rootKappa_le_of_le {c lam : ℚ} (hc : 1 < c) (hcl : c ≤ lam) (j : ℕ) :
    rootKappa c lam j ≤ c / (c - 1) := by
  have hl : 0 < lam := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have h := rootKappa_le_geom hc hl j
  have hr : (c / lam) ^ j ≤ 1 :=
    pow_le_one₀ (div_nonneg (by linarith) hl.le) ((div_le_one hl).mpr hcl)
  have hn : 0 ≤ c / (c - 1) := div_nonneg (by linarith) hc1.le
  calc rootKappa c lam j ≤ c / (c - 1) * (c / lam) ^ j := h
    _ ≤ c / (c - 1) * 1 := mul_le_mul_of_nonneg_left hr hn
    _ = c / (c - 1) := mul_one _

theorem rootKappa_le_small {c lam : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hl : 0 < lam) (j : ℕ) :
    rootKappa c lam j ≤ ((j : ℚ) + 1) / lam ^ j := by
  have h1 : rootSum c j ≤ (j : ℚ) + 1 := by
    calc rootSum c j = ∑ i ∈ range (j + 1), c ^ i := rfl
      _ ≤ ∑ i ∈ range (j + 1), (1 : ℚ) :=
          Finset.sum_le_sum (fun i _ => pow_le_one₀ hc0 hc1)
      _ = (j : ℚ) + 1 := by simp
  unfold rootKappa
  gcongr

#print axioms rootKappa_le_geom
#print axioms rootKappa_le_of_le
#print axioms rootKappa_le_small
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
