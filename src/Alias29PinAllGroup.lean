import Alias29PinAllBucket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
abbrev Bundle8 (H : Type) := Finset H × (H → Run) × Finset H
def tag8 (t : Whole H) : Bundle8 H := (t.used,t.run,t.team)
def tagPrice (g : H → Status) (k : Bundle8 H) :=
  (Whole.mk k.2.1 (fun _ => none) k.2.2).raw * ∏ j ∈ k.1, density (g j)
def size8 (R : Ranks H) (k : Bundle8 H) :=
  (∑ n ∈ shapes8 R k.1 k.2.1 k.2.2,variants n) * (spare k.1 k.2.1 k.2.2).card.factorial
theorem tagNN (g : H → Status) (k : Bundle8 H) : 0 ≤ tagPrice g k := by
  unfold tagPrice Whole.raw Whole.mergedFee merged
  refine mul_nonneg (mul_nonneg (by positivity) (prod_nonneg ?_)) (prod_nonneg ?_)
  · intro j _
    unfold bits8;positivity
  intro j _
  unfold density;positivity
theorem compressed (A : Finset (Whole H)) (ok : ∀ t ∈ A,t.possible w R g) :
    ∑ t ∈ A,t.flat g ≤ ∑ k ∈ A.image tag8, (size8 R k:ℚ)*tagPrice g k := by
  have h : ∀ t ∈ A, tag8 t ∈ A.image tag8 := fun t ht => mem_image_of_mem _ ht
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_le_sum
  intro k _
  have p : A.filter (fun t => tag8 t=k) ⊆ pack8 w R k.1 k.2.1 k.2.2 := by
    intro t ht
    obtain ⟨v,e⟩ := mem_filter.mp ht
    rw [←e]
    exact packMem (ok t v)
  have z : (A.filter fun t => tag8 t=k).card ≤ size8 R k :=
    (card_le_card p).trans (bucketCount ..)
  have a : (∑ t ∈ A.filter (fun t => tag8 t=k), t.flat g) =
      ∑ _t ∈ A.filter (fun t => tag8 t=k), tagPrice g k := by
    apply sum_congr rfl
    intro t ht
    rw [←(mem_filter.mp ht).2]
    rfl
  rw [a,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z) (tagNN g k)
#print axioms compressed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
