import Uniform2754FinalPacketAverage21
import Uniform2754ImagesFill
namespace Alias29.U2754.Images
open Finset Short2755.Windows ShrincsGolf ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000

private theorem mean_cast {A : Type} [Fintype A] (run : A → ℚ) (n : ℕ) (y : ℚ)
    (h : (∑ r, run r) * n / Fintype.card A ≤ y) :
    (𝔼 r, (run r : ℝ)) * n ≤ (y : ℝ) := by
  rw [expect_eq_sum_div_card,card_univ,div_mul_eq_mul_div]
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_sum,Rat.cast_natCast] using
    (Rat.cast_le (K:=ℝ)).mpr h

variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
theorem installedAverage (reward : (↥D → BitVec 256) → ℝ) (run : RawTable → ℚ)
    (pay : (Packet → List ℕ) → ℚ) (nn : ∀ a ∈ layouts, 0 ≤ pay a)
    (perRaw : ∀ r, (𝔼 z, reward (install seed D cover r z)) ≤ (run r:ℝ))
    (cost : ∀ a ∈ layouts, (∑ r : RawTable with unpackCoefficients r = a, run r) ≤
      ((univ.filter fun r : RawTable => unpackCoefficients r = a).card : ℚ) * pay a) :
    (𝔼 h, reward h) * fieldCount ≤ ((biasFactor * ∑ a ∈ layouts, pay a : ℚ):ℝ) := by
  refine le_trans ?_ (mean_cast run _ _ (averageLayout run pay nn cost))
  rw [← install_law seed D cover reward,ex_prod]
  exact mul_le_mul_of_nonneg_right (expect_le_expect (fun r _ => perRaw r)) (Nat.cast_nonneg _)
#print axioms installedAverage
end
end Alias29.U2754.Images
