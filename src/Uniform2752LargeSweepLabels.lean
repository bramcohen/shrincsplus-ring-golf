import Uniform2752LargeSweepPrefix

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {S L X Y : Type} [Fintype L]

/-- Weight of one specified sequence of label choices. -/
def pathPrice : {n : ℕ} → (Fin n → Contact S L X) → S → (Fin n → L) → ℚ
  | 0, _, _, _ => 1
  | _+1, v, s, f => (v 0).cost s (f 0) *
      pathPrice (fun i => v i.succ) ((v 0).next s (f 0)) (fun i => f i.succ)

theorem assignments_eq {n : ℕ} (v : Fin n → Contact S L X) (s : S) :
    assignments (List.ofFn v) s = ∑ f : Fin n → L, pathPrice v s f := by
  induction n generalizing s with
  | zero => simp [assignments,pathPrice]
  | succ n ih =>
    rw [List.ofFn_succ,assignments,← Equiv.sum_comp
      (Fin.consEquiv (fun _ : Fin (n+1) => L)) (pathPrice v s),Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    change _ = pathPrice v s (Fin.cons l f)
    rw [pathPrice]
    simp only [Fin.cons_zero,Fin.cons_succ]

/-- An outcome may admit many label witnesses. No independence between
the witness events is needed for this sum. -/
theorem assignments_cover {n : ℕ} (v : Fin n → Contact S L X) (s : S)
    (I : Finset Y) (w : Y → ℚ) (C : (Fin n → L) → Finset Y)
    (hw : ∀ y, 0 ≤ w y) (hit : ∀ y ∈ I, ∃ f, y ∈ C f)
    (price : ∀ f, ∑ y ∈ C f, w y ≤ pathPrice v s f) :
    ∑ y ∈ I, w y ≤ assignments (List.ofFn v) s := by
  classical
  rw [assignments_eq]
  calc
    _ ≤ ∑ y ∈ I, ∑ f : Fin n → L, if y ∈ C f then w y else 0 := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨f,hf⟩ := hit y hy
      exact le_trans (le_of_eq (if_pos hf).symm) (single_le_sum
        (f := fun g => if y ∈ C g then w y else 0)
        (fun g _ => by split <;> simp [hw]) (mem_univ f))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun f _ => le_trans ?_ (price f)
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.mp hy).2)
        (fun y _ _ => hw y)
variable {S L X Y : Type} [Fintype L] [DecidableEq L]

def labelPrice : {n : ℕ} → (Fin n → Contact S L X) → S → (Fin n → L) → L → ℚ
  | 0, _, _, _, _ => 1
  | _+1, v, s, f, l => (if l = f 0 then (v 0).cost s l else 1) *
      labelPrice (fun i => v i.succ) ((v 0).next s (f 0)) (fun i => f i.succ) l

theorem path_factor {n : ℕ} (v : Fin n → Contact S L X) (s : S) (f : Fin n → L) :
    pathPrice v s f = ∏ l, labelPrice v s f l := by
  induction n generalizing s with
  | zero => simp [pathPrice,labelPrice]
  | succ n ih =>
    rw [pathPrice,ih]
    simp only [labelPrice,prod_mul_distrib]
    simp

theorem fixed_labels [Fintype Y] {n : ℕ} (v : Fin n → Contact S L X)
    (s : S) (f : Fin n → L) (μ : L → Y → ℚ) (W : L → Finset Y)
    (hμ : ∀ l y, 0 ≤ μ l y)
    (cost : ∀ l, ∑ y ∈ W l, μ l y ≤ labelPrice v s f l) :
    ∑ a ∈ Fintype.piFinset W, ∏ l, μ l (a l) ≤ pathPrice v s f := by
  rw [path_factor,← prod_univ_sum W μ]
  exact prod_le_prod (fun l _ => sum_nonneg fun y _ => hμ l y) (fun l _ => cost l)

/-- Each label is sampled independently. All uses of a fixed label
are constrained together by one set of possible tapes. -/
theorem labels_cover [Fintype Y] {n : ℕ} (v : Fin n → Contact S L X) (s : S)
    (I : Finset (L → Y)) (μ : L → Y → ℚ) (W : (Fin n → L) → L → Finset Y)
    (hμ : ∀ l y, 0 ≤ μ l y)
    (hit : ∀ a ∈ I, ∃ f, ∀ l, a l ∈ W f l)
    (cost : ∀ f l, ∑ y ∈ W f l, μ l y ≤ labelPrice v s f l) :
    ∑ a ∈ I, ∏ l, μ l (a l) ≤ assignments (List.ofFn v) s := by
  apply assignments_cover v s I _ (fun f => Fintype.piFinset (W f))
    (fun a => prod_nonneg fun l _ => hμ l _) _ (fun f => fixed_labels v s f μ (W f) hμ (cost f))
  intro a ha
  obtain ⟨f,hf⟩ := hit a ha
  exact ⟨f,Fintype.mem_piFinset.mpr hf⟩

#print axioms labels_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
