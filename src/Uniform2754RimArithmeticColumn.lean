import Uniform2754RimArithmeticCenterProof
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

def columnStep (k : ℕ → ℕ → ℤ) (g : ℕ → ℤ) (c : ℕ) : ℤ :=
  ((List.range (c+1)).map fun i => k c i * g i).sum

theorem columnStep_eq (k : ℕ → ℕ → ℤ) (g t : ℕ → ℤ)
    (hk : ∀ c i, c ≤ 78 → k c i = centerKernel c i)
    (hg : ∀ i, i ≤ 78 → g i = t i) (c : ℕ) (hc : c ≤ 78) :
    columnStep k g c = centerStep t c := by
  unfold columnStep centerStep
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [hk c i hc,hg i (by have := List.mem_range.mp hi; omega)]

theorem column_eq (k : ℕ → ℕ → ℤ) (g : ℕ → ℤ)
    (hk : ∀ c i, c ≤ 78 → k c i = centerKernel c i)
    (hg : ∀ i, i ≤ 78 → g i = centerGuard i) (c : ℕ) (hc : c ≤ 78) :
    numerator c 0 = columnStep k (columnStep k g) c := by
  rw [numerator_center]
  exact (columnStep_eq k _ _ hk (columnStep_eq k g _ hk hg) c hc).symm

/-- Reusable integer test, indexed by the outer center count. -/
def columnTest (k : ℕ → ℕ → ℤ) (g t : ℕ → ℤ) :=
  (List.range 79).all fun c => decide (columnStep k (columnStep k g) c = t c)

theorem column_sound (k : ℕ → ℕ → ℤ) (g t : ℕ → ℤ)
    (hk : ∀ c i, c ≤ 78 → k c i = centerKernel c i)
    (hg : ∀ i, i ≤ 78 → g i = centerGuard i) (test : columnTest k g t = true)
    (c : ℕ) (hc : c ≤ 78) : numerator c 0 = t c := by
  rw [column_eq k g hk hg c hc]
  exact of_decide_eq_true (List.all_eq_true.mp test c (List.mem_range.mpr (by omega)))

#print axioms column_sound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
