import Uniform2754IncompleteWaveSlipCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
theorem reuseSplit (U V : Finset (Fin n)) (dis : Disjoint U V) (l : ℕ)
    (q p : Finset (Fin n) → ℚ≥0) :
    ∑ R ∈ (U ∪ V).powersetCard l, q (R ∩ U) * p (R ∩ V) ≤
      ∑ j ∈ range (l+1), (∑ X ∈ U.powersetCard j, q X) *
        (∑ Y ∈ V.powersetCard (l-j), p Y) := by
  let D := (range (l+1)).sigma fun j => U.powersetCard j ×ˢ V.powersetCard (l-j)
  let f := fun R : Finset (Fin n) =>
    (⟨(R ∩ U).card,R ∩ U,R ∩ V⟩ : Σ _ : ℕ, Finset (Fin n) × Finset (Fin n))
  let val := fun z : Σ _ : ℕ, Finset (Fin n) × Finset (Fin n) => q z.2.1 * p z.2.2
  have eq (R) (m : R ∈ (U ∪ V).powersetCard l) : (R ∩ U) ∪ (R ∩ V) = R := by
    rw [←inter_union_distrib_left,inter_eq_left.mpr (mem_powersetCard.mp m).1]
  have inj : Set.InjOn f ↑((U ∪ V).powersetCard l) := by
    intro R hr S hs e
    have h := congrArg (fun z : Σ _ : ℕ, Finset (Fin n) × Finset (Fin n) =>
      z.2.1 ∪ z.2.2) e
    exact (eq _ hr).symm.trans (h.trans (eq _ hs))
  have sub : ((U ∪ V).powersetCard l).image f ⊆ D := by
    intro z hz
    obtain ⟨R,m,rfl⟩ := mem_image.mp hz
    have size := congrArg Finset.card (eq R m)
    rw [card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
      (mem_powersetCard.mp m).2] at size
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le.intro size)),
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩,
        mem_powersetCard.mpr ⟨inter_subset_right,show (R ∩ V).card = l-(R ∩ U).card by omega⟩⟩⟩
  refine le_trans (b:=∑ z ∈ D, val z) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => zero_le)
    rw [sum_image inj]
  unfold D val
  rw [sum_sigma]
  refine sum_le_sum fun j _ => ?_
  rw [sum_product,sum_mul]
  exact sum_le_sum fun _ _ => by rw [mul_sum]

#print axioms reuseSplit
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
