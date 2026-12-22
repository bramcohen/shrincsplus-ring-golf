import Uniform2754LightMenuPeak

/-! UNTESTED. For four of the six groups there is at most one possible
initial count. A reversed interval contributes zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
namespace FitMenu

def peakRange (lo hi : ℕ) (f : ℕ → ℕ) :=
  peak (fun i => f (lo+i)) (hi+1-lo)

theorem peakRange_le (lo hi : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    peakRange lo hi f ≤ a ↔ ∀ k, lo ≤ k → k ≤ hi → f k ≤ a := by
  rw [peakRange, peak_le]
  constructor
  · intro all k hk upper
    have h := all (k-lo) (by omega)
    rwa [Nat.add_sub_of_le hk] at h
  · intro all i hi'
    exact all (lo+i) (by omega) (by omega)

def groupEnd (q g : ℕ) := if g%3 = 2 then q else min q (g%3)

theorem group_range (q k g : ℕ) (hg : g < 6) :
    g%3 ≤ k ∧ k ≤ groupEnd q g ↔
      k ≤ q ∧ groupOf (decide (3 ≤ g)) k = g := by
  unfold groupEnd groupOf
  by_cases flag : 3 ≤ g
  · rw [decide_eq_true flag]
    change _ ↔ k ≤ q ∧ 3 * 1 + min k 2 = g
    split <;> omega
  · rw [decide_eq_false flag]
    change _ ↔ k ≤ q ∧ 3 * 0 + min k 2 = g
    split <;> omega

#print axioms peakRange_le
#print axioms group_range
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
