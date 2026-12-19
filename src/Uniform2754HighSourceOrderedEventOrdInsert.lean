import Mathlib.Tactic
/-!
The insertion inequality and its ordered (first-term) form (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Mathlib only.

For a finite set `s` and nonnegative `x`:
* `Insert.insert_bound` (I1) : `∏ (1 + x i) - 1 ≤ ∑ x i * ∏_{j ≠ i} (1 + x j)`.
* `Insert.insert_ordered` (I2) : for a linear order, `∏ (1 + x i) - 1 = ∑ x i * ∏_{j < i} (1 + x j)` (exact telescoping, no sign condition).
* `Insert.filter_lt_prod_le`, `Insert.insert_ordered_le` : each ordered term is at most the I1 term, so I2 gives the I1 bound again.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace Insert
noncomputable section

theorem insert_ordered {ι : Type*} [LinearOrder ι] (x : ι → ℚ) (s : Finset ι) :
    ∏ i ∈ s, (1 + x i) - 1 = ∑ i ∈ s, x i * ∏ j ∈ s.filter (fun j => j < i), (1 + x j) := by
  refine Finset.induction_on_max s ?_ ?_
  · simp
  · intro a s ha ih
    have han : a ∉ s := fun h => lt_irrefl a (ha a h)
    have e1 : (insert a s).filter (fun j => j < a) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hl⟩
        · exfalso
          rw [h] at hl
          exact lt_irrefl _ hl
        · exact h
      · intro h
        exact ⟨Or.inr h, ha j h⟩
    have e2 : ∀ i ∈ s, (insert a s).filter (fun j => j < i) = s.filter (fun j => j < i) := by
      intro i hi
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hl⟩
        · exfalso
          rw [h] at hl
          exact absurd (ha i hi) (not_lt.mpr hl.le)
        · exact ⟨h, hl⟩
      · rintro ⟨h, hl⟩
        exact ⟨Or.inr h, hl⟩
    have e3 : ∑ i ∈ s, x i * ∏ j ∈ (insert a s).filter (fun j => j < i), (1 + x j) =
        ∑ i ∈ s, x i * ∏ j ∈ s.filter (fun j => j < i), (1 + x j) :=
      Finset.sum_congr rfl fun i hi => by rw [e2 i hi]
    rw [Finset.prod_insert han, Finset.sum_insert han, e1, e3]
    linear_combination ih

theorem one_le_prod_one_add {ι : Type*} [DecidableEq ι] (x : ι → ℚ) (u : Finset ι)
    (hx : ∀ i ∈ u, 0 ≤ x i) : 1 ≤ ∏ j ∈ u, (1 + x j) := by
  revert hx
  refine Finset.induction_on u ?_ ?_
  · intro _
    simp
  · intro a t hat ih hx
    rw [Finset.prod_insert hat]
    have h1 := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have h2 := hx a (Finset.mem_insert_self a t)
    have h3 : 0 ≤ x a * ∏ j ∈ t, (1 + x j) := mul_nonneg h2 (by linarith)
    nlinarith

theorem insert_bound {ι : Type*} [DecidableEq ι] (x : ι → ℚ) (s : Finset ι)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, (1 + x i) - 1 ≤ ∑ i ∈ s, x i * ∏ j ∈ s.erase i, (1 + x j) := by
  revert hx
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t hat ih hx
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a t)
    have hxt : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have ih' := ih hxt
    have e : ∑ i ∈ t, x i * ∏ j ∈ (insert a t).erase i, (1 + x j) =
        (1 + x a) * ∑ i ∈ t, x i * ∏ j ∈ t.erase i, (1 + x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => hat (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h => hat (Finset.mem_of_mem_erase h))]
      ring
    have hT : 0 ≤ ∑ i ∈ t, x i * ∏ j ∈ t.erase i, (1 + x j) := by
      refine Finset.sum_nonneg fun i hi => mul_nonneg (hxt i hi) (Finset.prod_nonneg fun j hj => ?_)
      linarith [hxt j (Finset.mem_of_mem_erase hj)]
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Finset.erase_insert hat, e]
    nlinarith [mul_nonneg hxa hT]

theorem filter_lt_prod_le {ι : Type*} [LinearOrder ι] (x : ι → ℚ) (s : Finset ι)
    (hx : ∀ i ∈ s, 0 ≤ x i) (i : ι) :
    ∏ j ∈ s.filter (fun j => j < i), (1 + x j) ≤ ∏ j ∈ s.erase i, (1 + x j) := by
  have hsub : s.filter (fun j => j < i) ⊆ s.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_erase.mpr ⟨ne_of_lt hj.2, hj.1⟩
  have h := Finset.prod_sdiff hsub (f := fun j => 1 + x j)
  have h1 : 1 ≤ ∏ j ∈ s.erase i \ s.filter (fun j => j < i), (1 + x j) :=
    one_le_prod_one_add x _
      (fun j hj => hx j (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hj).1))
  have h0 : 0 ≤ ∏ j ∈ s.filter (fun j => j < i), (1 + x j) :=
    Finset.prod_nonneg fun j hj => by
      have := hx j (Finset.mem_filter.mp hj).1
      linarith
  rw [← h]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

theorem insert_ordered_le {ι : Type*} [LinearOrder ι] (x : ι → ℚ) (s : Finset ι)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, (1 + x i) - 1 ≤ ∑ i ∈ s, x i * ∏ j ∈ s.erase i, (1 + x j) := by
  rw [insert_ordered x s]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (filter_lt_prod_le x s hx i) (hx i hi)

#print axioms insert_ordered
#print axioms insert_bound
#print axioms insert_ordered_le
end
end Insert
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
