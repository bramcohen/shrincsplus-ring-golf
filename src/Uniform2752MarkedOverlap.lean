import Uniform2752MarkedTail

/-!
# One possible witness among the prescribed labels

In LargePhysical2752 §4 a single helper must resolve a turn. That
helper may itself be one of the 13 prescribed centers. For that
coordinate use the joint bound on B ∩ D. Only different coordinates
are separated using the product law.
-/
set_option autoImplicit false

namespace Uniform2752.Spill
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

private theorem rectangle (w : ι → ℚ) (C : Fin q → Finset ι) :
    ∑ x : Fin q → ι, piWt w x * ∏ l, ind (x l ∈ C l) =
      ∏ l, ∑ i ∈ C l, w i := by
  unfold piWt
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l i => w i * ind (i ∈ C l))]
  refine prod_congr rfl fun l _ => ?_
  unfold ind
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem one_witness (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (B D : Fin q → Finset ι) (S : Finset (Fin q)) (j : Fin q) {p d : ℚ}
    (hb : ∀ l, ∑ i ∈ B l, w i ≤ p) (hd : ∑ i ∈ D j, w i ≤ d)
    (hbj : j ∈ S → ∑ i ∈ B j ∩ D j, w i ≤ p*d) :
    ∑ x : Fin q → ι, piWt w x * ind (S ⊆ hits B x) * ind (x j ∈ D j) ≤ p^S.card * d := by
  let C (l : Fin q) := (if l ∈ S then B l else univ) ∩ (if l = j then D l else univ)
  have equiv (x : Fin q → ι) : univ ⊆ hits C x ↔ S ⊆ hits B x ∧ x j ∈ D j := by
    constructor
    · intro h
      constructor
      · intro l hl
        have t := (mem_inter.mp (mem_filter.mp (h (mem_univ l))).2).1
        exact mem_filter.mpr ⟨mem_univ _, by simpa [hl] using t⟩
      · have t := (mem_inter.mp (mem_filter.mp (h (mem_univ j))).2).2
        simpa using t
    · rintro ⟨h,hj⟩ l _
      refine mem_filter.mpr ⟨mem_univ _, mem_inter.mpr ⟨?_, ?_⟩⟩
      · split
        next hl => exact (mem_filter.mp (h hl)).2
        next => exact mem_univ _
      · split
        next e => subst l; exact hj
        next => exact mem_univ _
  calc
    _ = ∑ x : Fin q → ι, piWt w x * ∏ l, ind (x l ∈ C l) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_assoc, prod_ind]
      unfold ind
      by_cases h : S ⊆ hits B x <;> by_cases e : x j ∈ D j <;> simp [equiv, h, e]
    _ = ∏ l, ∑ i ∈ C l, w i := rectangle w C
    _ ≤ ∏ l : Fin q, (if l ∈ S then p else 1) * (if l = j then d else 1) := by
      refine prod_le_prod (fun l _ => sum_nonneg fun i _ => hw i) fun l _ => ?_
      by_cases h : l = j
      · subst l
        by_cases m : j ∈ S
        · simpa [C,m] using hbj m
        · simpa [C,m] using hd
      · by_cases m : l ∈ S
        · simpa [C,m,h] using hb l
        · simp [C,m,h,hw1]
    _ = p^S.card * d := by
      rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one,
        filter_mem_eq_inter, univ_inter, prod_const]
      simp

/-- Sum over all possible resolving labels, including prescribed ones. -/
theorem marked_subset (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (B D : Fin q → Finset ι) (S : Finset (Fin q)) {p d : ℚ}
    (hb : ∀ l, ∑ i ∈ B l, w i ≤ p) (hd : ∀ j, ∑ i ∈ D j, w i ≤ d)
    (both : ∀ j ∈ S, ∑ i ∈ B j ∩ D j, w i ≤ p*d)
    (bad : (Fin q → ι) → Prop) [DecidablePred bad]
    (necessary : ∀ x, bad x → ∃ j, x j ∈ D j) :
    ∑ x : Fin q → ι, piWt w x * ind (bad x) * ind (S ⊆ hits B x) ≤
      q * (p^S.card * d) := by
  let f (x : Fin q → ι) (j : Fin q) := piWt w x * ind (S ⊆ hits B x) * ind (x j ∈ D j)
  have nn (x : Fin q → ι) (j : Fin q) : 0 ≤ f x j := by
    have h : 0 ≤ piWt w x := prod_nonneg fun l _ => hw (x l)
    unfold f ind
    split_ifs <;> simp [h]
  calc
    _ ≤ ∑ x : Fin q → ι, ∑ j : Fin q, f x j := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : bad x
      · obtain ⟨j,hj⟩ := necessary x h
        refine le_trans ?_ (single_le_sum (f := f x) (fun i _ => nn x i) (mem_univ j))
        simp [f, ind, h, hj]
      · simpa [ind, h] using sum_nonneg (s := univ) (fun j _ => nn x j)
    _ = ∑ j : Fin q, ∑ x : Fin q → ι, f x j := sum_comm
    _ ≤ ∑ _j : Fin q, p^S.card * d :=
      sum_le_sum fun j _ => one_witness w hw hw1 B D S j hb (hd j) (both j)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Uniform2752.Spill
