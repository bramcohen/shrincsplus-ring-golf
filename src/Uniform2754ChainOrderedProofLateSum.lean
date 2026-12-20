import Uniform2754ChainOrderedProofLateMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

/-- All targets use the same template family. The physical witness may
vary with both the target and the bucket. -/
theorem late_filtered (lo : 10 ≤ j) (hi : j ≤ 25) (small : m.val < 8) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤ Load.unitCap k *
      ∑ g ∈ filtered k n j m, charge n g * avg (rest k n j g) := by
  apply (filteredPrice (by omega : j < 44) m (Or.inl small)).trans
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have he : avg (fun y => ∑ g ∈ filtered k n j m, charge n g * rest k n j g y) =
      ∑ g ∈ filtered k n j m, charge n g * avg (rest k n j g) := by
    unfold avg
    rw [sum_comm,sum_div]
    simp only [← mul_sum,mul_div_assoc]
  rw [← he]
  exact avgMono fun y => sum_le_sum fun g hg => drawBound_ten lo hg y

theorem late_templates (lo : 10 ≤ j) (hi : j ≤ 25) (small : m.val < 8)
    (price : List Tile → ℚ)
    (hn : ∀ g ∈ templates 11 (m.val+3), 0 ≤ price g)
    (hr : ∀ g ∈ filtered k n j m, avg (rest k n j g) ≤ price g) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤ Load.unitCap k *
      ∑ g ∈ templates 11 (m.val+3), charge n g * price g := by
  apply (late_filtered lo hi small).trans
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have hc (g : List Tile) : 0 ≤ charge n g := by unfold charge; positivity
  apply le_trans (sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hr g hg) (hc g))
  apply sum_le_sum_of_subset_of_nonneg
  · have hs : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.span j = 11 := min_eq_left (by omega)
    unfold filtered
    rw [Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.choices,if_pos small,hs]
    exact filter_subset _ _
  · exact fun g hg _ => mul_nonneg (hc g) (hn g hg)

#print axioms late_templates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
