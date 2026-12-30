import Uniform2752LargeSweepChain
import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

open _root_.Short2755.Primary.RootGame.Alias29.Contacts
variable {S L Y I : Type} [Fintype L] [DecidableEq L] [Fintype Y]

theorem path_nn {n : ℕ} (v : Fin n → Contact S L X) (s : S) (f : Fin n → L) :
    0 ≤ pathPrice v s f := by
  induction n generalizing s with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [pathPrice]
    exact mul_nonneg ((v 0).hc _ _) (ih _ _ _)

theorem named_records {n : ℕ} (v : Fin n → Contact S L X) (s : S)
    (terms : Finset I) (names : I → Fin n → L) (tapes : I → L → Y) (w : I → ℚ)
    (W : (Fin n → L) → L → Finset Y) (μ : L → Y → ℚ) (p : L → Y → Path)
    (hμ : ∀ l y, 0 ≤ μ l y)
    (hit : ∀ i ∈ terms, ∀ l, tapes i l ∈ W (names i) l)
    (grouped : ∀ f a, (∑ i ∈ terms with names i = f ∧ tapes i = a, w i) ≤
      ∏ l, μ l (a l))
    (u : ℚ) (hu : 0 ≤ u) (scale : (Fin n → L) → L → ℚ)
    (D : (Fin n → L) → L → ℕ)
    (size : ∀ f ∈ terms.image names, ∏ l, scale f l ≤ u)
    (cost : ∀ f ∈ terms.image names, ∀ l,
      witnessed (p l) (μ l) (W f l) (D f l) (labelPrice v s f l * scale f l)) :
    ∑ i ∈ terms, w i ≤ assignments (List.ofFn v) s * u := by
  rw [← sum_fiberwise_of_maps_to (fun i _ => mem_univ (names i)),assignments_eq,sum_mul]
  refine sum_le_sum fun f _ => ?_
  by_cases hf : f ∈ terms.image names
  · have map : ∀ i ∈ terms.filter (fun i => names i = f), tapes i ∈ Fintype.piFinset (W f) := by
      intro i hi
      obtain ⟨h,e⟩ := mem_filter.mp hi
      rw [← e]
      exact Fintype.mem_piFinset.mpr (hit i h)
    rw [← sum_fiberwise_of_maps_to map]
    apply le_trans (b := ∑ a ∈ Fintype.piFinset (W f), ∏ l, μ l (a l))
    · refine sum_le_sum fun a _ => ?_
      rw [filter_filter]
      exact grouped f a
    · rw [← prod_univ_sum (W f) μ]
      have h := prod_le_prod (s := univ)
        (fun l _ => sum_nonneg (s := W f l) fun y _ => hμ l y)
        (fun l _ => witnessed_mass (cost f hf l))
      rw [prod_mul_distrib,← path_factor] at h
      exact h.trans (mul_le_mul_of_nonneg_left (size f hf) (path_nn v s f))
  · have emp : terms.filter (fun i => names i = f) = ∅ := by
      ext i
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun h => hf (mem_image.mpr ⟨i,h.1,h.2⟩)
    rw [emp,sum_empty]
    exact mul_nonneg (path_nn v s f) hu

#print axioms path_nn
#print axioms named_records
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
