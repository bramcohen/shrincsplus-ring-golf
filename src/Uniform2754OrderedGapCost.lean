import Uniform2754OrderedGapUnion
import Uniform2754OrderedGapPrices

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

def dateTicks (k : Fin 3) (n j : ℕ) : ℕ :=
  if j < 2 then (quote58 k.val n).1 else (quote58 k.val n).2

theorem price58 {k : Fin 3} {n j : ℕ} (a : Active k n)
    (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) :
    commonPrice k n * (Load.unitCap k * (2049 * longRate58 n (j+12))) ≤
      (dateTicks k n j : ℚ) / 2^20 := by
  have m := areas58 ⟨n-29,by omega⟩ ⟨j,early⟩
  have p := prices58 ⟨n-29,by omega⟩ k
  dsimp only at m p
  rw [Nat.sub_add_cancel lo] at m p
  have test : check58 k n (if j < 2 then (lower58 n).1 else (lower58 n).2)
      (dateTicks k n j) := by
    unfold dateTicks
    split
    · exact (p a).1
    · exact (p a).2
  refine le_trans ?_ test
  apply mul_le_mul_of_nonneg_left _ (by unfold commonPrice Load.common; positivity)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℚ) ≤ 2049)
  exact div_le_div_of_nonneg_left (by positivity)
    (lt_of_lt_of_le zero_lt_one (one_le_pow₀ tiltLo58)) (pow_le_pow_right₀ tiltLo58 m)

/-- Only the first 57 lengths still need menu prices. The one extra tick
covers the separate long branch starting at length 64. -/
theorem gapPrice58 {k : Fin 3} {n j : ℕ} (a : Active k n)
    (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) :
    commonPrice k n * occurrenceCost (partialAt j 11) k n ≤
      (commonPrice k n *
        (∑ i : Fin 57, occurrenceCost (lengthEvent j ⟨i.val,by omega⟩) k n) +
        (dateTicks k n j : ℚ)/2^20) + 1/2^20 := by
  rw [partitionGap,mul_add]
  refine add_le_add ?_ (longEstimate a lo hi early)
  have h := mul_le_mul_of_nonneg_left (short58 k lo hi early)
    (by unfold commonPrice Load.common; positivity : 0 ≤ commonPrice k n)
  rw [mul_add] at h
  exact h.trans (add_le_add le_rfl (price58 a lo hi early))

#print axioms gapPrice58
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
