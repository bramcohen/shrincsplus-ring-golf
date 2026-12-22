import Uniform2754CompletePolynomial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
open Finset
variable {α : Type} [DecidableEq α]

def surcharge (M : Finset α) (level : α → ℕ) (i : α) : ℚ :=
  if i ∈ M then 1 + excess (level i) else 1

def markedFactor (M A : Finset α) (level : α → ℕ) : ℚ :=
  1 + ∑ T ∈ marked (M ∩ A), weight level T

theorem markedFactor_empty (M : Finset α) (level : α → ℕ) : markedFactor M ∅ level = 1 := by
  simp [markedFactor,marked,sum_filter]

theorem choosePivot (A M : Finset α) (level : α → ℕ) (h : A.Nonempty) :
    ∃ p ∈ A, (∏ i ∈ A.erase p, surcharge M level i) ≤ markedFactor M A level := by
  have eq (p : α) : (∏ i ∈ A.erase p, surcharge M level i) =
      ∏ i ∈ (M ∩ A).erase p, (1 + excess (level i)) := by
    unfold surcharge
    rw [← prod_filter]
    have sets : (A.erase p).filter (fun i => i ∈ M) = (M ∩ A).erase p := by
      ext i
      simp only [mem_filter,mem_inter,mem_erase]
      tauto
    rw [sets]
  by_cases pos : ∃ i ∈ M ∩ A, 1 ≤ level i
  · obtain ⟨i,hi,lo⟩ := pos
    obtain ⟨p,hp,top⟩ := exists_max_image (M ∩ A) level ⟨i,hi⟩
    refine ⟨p,(mem_inter.mp hp).2,?_⟩
    rw [eq]
    exact omitMax _ level p hp (lo.trans (top i hi)) top
  obtain ⟨p,hp⟩ := h
  refine ⟨p,hp,?_⟩
  rw [eq,prod_eq_one]
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => weight_nn _ _)
  intro i hi
  have zero : level i = 0 := by
    have hn : ¬ 1 ≤ level i := fun e => pos ⟨i,(mem_erase.mp hi).2,e⟩
    omega
  simp [zero,excess]

theorem pivotBound (A M : Finset α) (level : α → ℕ) (h : A.Nonempty)
    (d : α → ℚ) (nn : ∀ i, 0 ≤ d i) :
    ∃ p ∈ A, (∏ i ∈ A, (if i = p then d i else d i * surcharge M level i)) ≤
      (∏ i ∈ A, d i) * markedFactor M A level := by
  obtain ⟨p,hp,le⟩ := choosePivot A M level h
  refine ⟨p,hp,?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left le (prod_nonneg fun i _ => nn i))
  rw [← prod_erase_mul _ _ hp,← prod_erase_mul A d hp,if_pos rfl,mul_right_comm _ (d p),
    ← prod_mul_distrib]
  exact congrArg (· * d p) (prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1)

#print axioms pivotBound
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
