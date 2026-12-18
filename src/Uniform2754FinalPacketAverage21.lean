import Uniform2754FinalPacketFiber21
namespace Alias29.U2754.Images
open Finset Short2755.Windows
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

private theorem aggregate {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (run : A → ℚ) (pay weight : B → ℚ) (n : ℕ)
    (eq : ∀ a, ((univ.filter fun r => f r = a).card:ℚ) * n / Fintype.card A = weight a)
    (cost : ∀ a ∈ univ.image f, (∑ r with f r = a, run r) ≤
      ((univ.filter fun r => f r = a).card:ℚ) * pay a) :
    (∑ r, run r) * n / Fintype.card A ≤ ∑ a ∈ univ.image f, weight a * pay a := by
  have h : ∀ r ∈ (univ : Finset A), f r ∈ univ.image f := fun r hr => mem_image_of_mem f hr
  rw [←sum_fiberwise_of_maps_to h, sum_mul, sum_div]
  apply sum_le_sum
  intro a ha
  rw [← eq a]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost a ha) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

def layouts := (univ : Finset RawTable).image unpackCoefficients

/-- A continuation may still use raw bits after observing its coefficients.
    Only its sum on each fiber is constrained. -/
theorem averageLayout (run : RawTable → ℚ) (pay : (Packet → List ℕ) → ℚ)
    (nn : ∀ a ∈ layouts, 0 ≤ pay a)
    (cost : ∀ a ∈ layouts, (∑ r : RawTable with unpackCoefficients r = a, run r) ≤
      ((univ.filter fun r : RawTable => unpackCoefficients r = a).card : ℚ) * pay a) :
    (∑ r, run r) * fieldCount / Fintype.card RawTable ≤ biasFactor * ∑ a ∈ layouts, pay a := by
  apply le_trans _ (layoutBound layouts id pay nn)
  exact aggregate unpackCoefficients run pay
    (fun a => ∏ i, packetWeight (packetGroup i) (a i)) fieldCount layoutDensity cost
#print axioms averageLayout
end
end Alias29.U2754.Images
