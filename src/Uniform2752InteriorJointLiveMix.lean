import Uniform2752InteriorJointSievePrice
import Uniform2752InteriorBandMixExchange

/-! JointLiveMix2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Finset
set_option autoImplicit false

private theorem setCost (l : List ℕ) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ l.toFinset, f i) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hf a))
    · rw [sum_insert h]
      exact add_le_add le_rfl ih

theorem liveMix {X : Type} (ds : List Change) (q n : ℕ) (menu : Menu)
    (W : ℕ → ℚ) (v : ℕ → X → ℚ) (y : X)
    (pos : ∀ d, 0 ≤ v d y) (le : ∀ d, W d ≤ sieveRate q menu n d)
    (offer : ∀ d < 13, W d ≠ 0 → d ∈ ds.map Prod.fst) :
    (∑ d ∈ Finset.range 13, v d y * W d) ≤
      mixture ds (sieveRate q menu n) (fun dv => v dv.1) y := by
  let f := fun d => v d y * sieveRate q menu n d
  have hf : ∀ i, 0 ≤ f i := fun i => mul_nonneg (pos i) (sieveNonneg q menu n i)
  let s := (Finset.range 13).filter (fun d => W d ≠ 0)
  have sub : s ⊆ (ds.map Prod.fst).toFinset := by
    intro d hd
    obtain ⟨r,t⟩ := mem_filter.mp hd
    exact List.mem_toFinset.mpr (offer d (mem_range.mp r) t)
  have cut : (∑ d ∈ s, v d y * W d) = ∑ d ∈ Finset.range 13, v d y * W d := by
    apply sum_subset (filter_subset _ _)
    intro d hd miss
    have z : W d = 0 := by
      by_contra hn
      exact miss (mem_filter.mpr ⟨hd,hn⟩)
    rw [z,mul_zero]
  rw [← cut]
  refine le_trans (b := ∑ d ∈ s, f d)
    (sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (le d) (pos d))) ?_
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hf i)).trans ?_
  simpa only [mixture,List.map_map,Function.comp_def,f] using setCost (ds.map Prod.fst) f hf

#print axioms liveMix
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
