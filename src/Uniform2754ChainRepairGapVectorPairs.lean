import Uniform2754ChainRepairGapPairsCensus
import Uniform2754ChainRepairGapVectorReuse

/-! Reduce short-window matched charges to products over surviving marks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped
open Finset
open scoped Classical
noncomputable section

theorem survivorCount {a : Shape} {w : Finset Spot} (nd : a.marks.Nodup)
    (ok : GapEdges.legal a.marks w) :
    (GapEdges.survivors a.marks w).length = (a.marks.toFinset \ w).card := by
  have sub : GapEdges.sources a.marks w ⊆ a.marks.toFinset := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact List.mem_toFinset.mpr (ok.2.2 z hz).2.1
  have same : (GapEdges.survivors a.marks w).toFinset = a.marks.toFinset \ GapEdges.sources a.marks w := by
    ext z
    simp [GapEdges.survivors]
  have distinct : (GapEdges.survivors a.marks w).Nodup := nd.filter _
  rw [← List.toFinset_card_of_nodup distinct,same,card_sdiff_of_subset sub,
    card_sdiff_of_subset ok.1,GapEdges.sources,card_image_of_injOn ok.2.1]

def aliasWeight (a : Shape) (w : Finset Spot) : ℚ :=
  (1/2:ℚ)^(∑ z ∈ w,(10-(GapEdges.fromTile a.marks w z).1))

def flagged (a : Shape) (p z : ℚ) (B : Spot → ℚ) :=
  ∑ w ∈ matchesFor a, aliasWeight a w *
    ((GapEdges.survivors a.marks w).map fun u => p+z*B u).prod

theorem matchedDiscount {a : Shape} {B : ℕ → Spot → ℚ} {M : ℕ → ℚ} {k : ℕ}
    {p z c : ℚ} (nd : a.marks.Nodup) (nb : ∀ u, 0 ≤ B k u)
    (np : 0 ≤ p) (nz : 0 ≤ z) (uz : z ≤ 1) (nc : 0 ≤ c)
    (cap : ∀ d, k ≤ d → M d ≤ c*p^d) :
    z^k * matchedPrice a M B k ≤ c*p^k * flagged a p z (B k) := by
  rw [matchedPrice, flagged, mul_sum, mul_sum]
  refine sum_le_sum fun w hw => ?_
  have len := survivorCount nd (mem_filter.mp hw).2
  have nn : 0 ≤ aliasWeight a w := by unfold aliasWeight; positivity
  have cost (b : ℕ) (_ : b ≤ k) :
      pairRate a w k M b ≤ aliasWeight a w*c*p^((GapEdges.survivors a.marks w).length+b) := by
    rw [len,mul_assoc,pairRate]
    refine mul_le_mul_of_nonneg_left ?_ nn
    split
    · exact cap _ (by assumption)
    · exact mul_nonneg nc (pow_nonneg np _)
  refine (SheetMass.discountReuse nb np nz uz _ k (mul_nonneg nn nc) cost).trans ?_
  exact le_of_eq (by ring)

#print axioms survivorCount
#print axioms matchedDiscount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped
