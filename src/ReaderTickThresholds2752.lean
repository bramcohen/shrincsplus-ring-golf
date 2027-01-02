import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! Matching service ticks by fee thresholds. See ReaderTickThresholds2752. -/
namespace Uniform2752.Reader
open Finset
set_option autoImplicit false

/-- Row thresholds suffice since the eligible tick sets are nested. -/
theorem tick_permutation_iff {ι R V : Type} [Fintype ι] [LinearOrder V]
    (row : ι → R) (fee : R → V) (tick : ι → V) :
    (∃ π : Equiv.Perm ι, ∀ i, fee (row i) ≤ tick (π i)) ↔
    ∀ r, (univ.filter fun i => fee r ≤ fee (row i)).card ≤
      (univ.filter fun j => fee r ≤ tick j).card := by
  classical
  constructor
  · rintro ⟨π, pay⟩ r
    rw [← card_image_of_injective (univ.filter fun i => fee r ≤ fee (row i)) π.injective]
    apply card_le_card
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (pay i)⟩
  · intro counts
    let eligible := fun i => univ.filter fun j => fee (row i) ≤ tick j
    have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion eligible).card := by
      intro s
      rcases s.eq_empty_or_nonempty with h | h
      · simp [h]
      obtain ⟨i, hi, least⟩ := s.exists_min_image (fun j => fee (row j)) h
      refine le_trans (card_le_card ?_) ((counts (row i)).trans (card_le_card ?_))
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _, least j hj⟩
      · intro j hj
        exact mem_biUnion.mpr ⟨i, hi, hj⟩
    obtain ⟨f, inj, pay⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' eligible).mp hall
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩),
      fun i => (mem_filter.mp (pay i)).2⟩

#print axioms tick_permutation_iff
end Uniform2752.Reader
