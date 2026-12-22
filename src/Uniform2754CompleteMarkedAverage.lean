import Uniform2754CompleteTargetAverage
import Uniform2754CompletePivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Density
variable {s n : ℕ}
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected

/-- For a fixed suffix assignment average the largest occupied excess.
The empty assignment keeps every lane at its original cardinality. -/
theorem markedEnlarge (h : s ≤ 46) (S : Fin n → Finset Seed) (A M : Finset (Fin n))
    (level : Fin n → ℕ) (d : Fin n → ℚ) (dn : ∀ i, 0 ≤ d i)
    (mean : ∀ i ∈ A, meanBound s (S i) (d i))
    (peak : ∀ i ∈ A, bounded s (S i) (d i * surcharge M level i))
    (F : Site → (Fin n → Seed) → ℚ) (G : (Fin n → Seed) → ℚ) (nn : ∀ z, 0 ≤ G z)
    (same : ∀ y x z, keys s x = shifted A y (keys s z) → F y x = G z) :
    (∑ y : Site, ∑ x ∈ Fintype.piFinset S, F y x) ≤
      2049 * ((∏ i ∈ A, d i) * markedFactor M A level) * ∑ z ∈ Fintype.piFinset (expand S A), G z := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · have eq (y : Site) (x : Fin n → Seed) : F y x = G x :=
      same y x x (by funext i; simp [shifted])
    have ex : expand S ∅ = S := by funext i; simp [expand]
    have unit : markedFactor M ∅ level = 1 := markedFactor_empty M level
    simp_rw [eq]
    rw [ex,unit,prod_empty,mul_one,mul_one,sum_const,nsmul_eq_mul,card_univ,
      show Fintype.card Site = 2049 from Fintype.card_fin _]
    norm_num
  obtain ⟨p,hp,cost⟩ := pivotBound A M level ha d dn
  let d' := fun i => if i = p then d i else d i * surcharge M level i
  have mean' : meanBound s (S p) (d' p) := by simpa [d'] using mean p hp
  have peak' : ∀ i ∈ A.erase p, bounded s (S i) (d' i) := by
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    simpa [d',ne] using peak i mem
  refine (averagedEnlarge h S A d' p hp mean' peak' F G nn same).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost (by norm_num))
    (sum_nonneg fun z _ => nn z)

#print axioms markedEnlarge
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
