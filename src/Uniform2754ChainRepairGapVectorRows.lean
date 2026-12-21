import Uniform2754ChainRepairGapPairsPortfolio
import Uniform2754ChainRepairGapVectorPairs

/-! Apply a common scalar bound to a whole row of short-window layouts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Finset AnyCut.Grouped
noncomputable section
variable {n j : ℕ} {k : Fin 3} {i : Fin 63} {J : Type} (F : Roster n k j i J)
    {T : Finset Layout} {b : Layout → ℕ → Spot → ℚ} {M : ℕ → ℚ} {p c z : ℚ}

def flagRow (T : Finset Layout) (b : Layout → ℕ → Spot → ℚ) (r : ℕ) (p z : ℚ) :=
  ∑ s ∈ T, flagged (geom F s) p z (Grouped.ceiling (geom F s) (b s) r)

theorem priceRowDiscount (r : ℕ) (nd : ∀ s ∈ T, s.2.Nodup)
    (nb : ∀ s ∈ T, ∀ h u, 0 ≤ b s h u)
    (np : 0 ≤ p) (nz : 0 ≤ z) (uz : z ≤ 1) (nc : 0 ≤ c)
    (cap : ∀ d, r ≤ d → M d ≤ c*p^d) :
    z^r * priceRow F M T b r ≤ c*p^r * flagRow F T b r p z := by
  rw [priceRow,flagRow,mul_sum,mul_sum]
  exact sum_le_sum fun s hs => matchedDiscount (nd s hs)
    (Grouped.ceilingNN _ (nb s hs) r) np nz uz nc cap

theorem priceRowPoint (r d : ℕ) (nd : ∀ s ∈ T, s.2.Nodup)
    (nb : ∀ s ∈ T, ∀ h u, 0 ≤ b s h u)
    (hp : 0 < p) (hz : 0 < z) (uz : z ≤ 1) :
    priceRow F (fun h => if h=d then 1 else 0) T b r ≤
      (if r ≤ d then 1/p^d else 0)*p^r * flagRow F T b r p z / z^r := by
  rw [le_div_iff₀ (pow_pos hz _),mul_comm]
  have nc : 0 ≤ (if r ≤ d then (1:ℚ)/p^d else 0) := by split <;> positivity
  refine priceRowDiscount F r nd nb hp.le hz.le uz nc ?_
  intro h hh
  by_cases e : h=d
  · subst h
    rw [if_pos rfl,if_pos hh,div_mul_cancel₀ _ (pow_pos hp d).ne']
  rw [if_neg e]
  exact mul_nonneg nc (pow_nonneg hp.le _)

theorem firstPriceCap (T : Finset Layout) (cap : ∀ d, M d ≤ c*p^d) :
    firstPrice F M T ≤ c * firstPrice F (fun d => p^d) T := by
  rw [firstPrice,firstPrice,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [carried,carried,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold penalty; positivity)
  simp only [pairRate,Nat.zero_le,if_true]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (cap _) (by positivity)

#print axioms priceRowPoint
#print axioms firstPriceCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
