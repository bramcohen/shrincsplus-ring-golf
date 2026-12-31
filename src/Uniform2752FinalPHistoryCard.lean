import Uniform2752FinalPCstDefs
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
theorem sparse_nonneg {X K : Type} (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) (M : ℚ)
  (h : Reentry.Sparse p key S d M) : 0 ≤ M := by
 have h0 := h ∅ (empty_subset _) (by intro x hx; simp at hx)
 simpa using h0
theorem card_le_keys {X K : Type} [DecidableEq K] (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) (M : ℚ)
  (h : Reentry.Sparse p key S d M) :
  (S.card : ℚ) ≤ ((S.image key).card : ℚ) * M := by
 have hM := sparse_nonneg p key S d M h
 let f : X → K × (Fin (44 - d) → Bool) := fun x => (key x, fun i => (p x).dir (d + i.val))
 have hfib : ∀ y ∈ S.image f, ((S.filter fun x => f x = y).card : ℚ) ≤ M / 2 ^ (44 - d) := by
  intro y _
  rw [le_div_iff₀ (by positivity)]
  refine h _ (filter_subset _ _) ?_
  intro x hx x' hx'
  have hx2 := (mem_filter.mp hx).2
  have hx2' := (mem_filter.mp hx').2
  have e : f x = f x' := hx2.trans hx2'.symm
  refine ⟨(Prod.ext_iff.mp e).1, fun i hdi hi44 => ?_⟩
  have e2 : (fun i : Fin (44 - d) => (p x).dir (d + i.val)) =
    fun i : Fin (44 - d) => (p x').dir (d + i.val) := (Prod.ext_iff.mp e).2
  have e3 := congrFun e2 ⟨i - d, by omega⟩
  simpa only [show d + (i - d) = i by omega] using e3
 have hcard : ((S.image f).card : ℚ) ≤ ((S.image key).card : ℚ) * 2 ^ (44 - d) := by
  have hsub : S.image f ⊆ (S.image key) ×ˢ (univ : Finset (Fin (44 - d) → Bool)) := by
   intro y hy
   obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
   exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
  have h3 := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h3
  exact_mod_cast h3
 calc (S.card : ℚ) = ∑ y ∈ S.image f, ((S.filter fun x => f x = y).card : ℚ) := by
       exact_mod_cast card_eq_sum_card_image f S
  _ ≤ ∑ y ∈ S.image f, M / 2 ^ (44 - d) := sum_le_sum hfib
  _ = ((S.image f).card : ℚ) * (M / 2 ^ (44 - d)) := by rw [sum_const, nsmul_eq_mul]
  _ ≤ (((S.image key).card : ℚ) * 2 ^ (44 - d)) * (M / 2 ^ (44 - d)) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg hM (by positivity))
  _ = ((S.image key).card : ℚ) * M := by field_simp
end
end Uniform2754.ChainDetailed.Product
