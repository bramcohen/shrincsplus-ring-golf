import Uniform2754HighSourceOrderedEventOrdAntiGeom
/-!
Step 2(b) of Dan's statement, base case (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`antipodal_kids_two_runs` : for a run `avIvl x l ∪ avIvl (sh x) l` with `l <= 511`, two antipodal kids `step p b` and `step p' b' = sh (step p b)`
cannot have BOTH parents `p, p'` in that run.  So an antipodal pair of pins at date `s+1` (the sites of a FREE run, each with a parent among the pins
of the date before) has its two parents in two DIFFERENT runs of `Q_s` (parents differ by 512, 1536 or 1537, `antipodal_parent_offsets`,
while two sites of one run differ by less than `l` or by `1024 +- l`).
`parents_in_run_cases` : the position of a site of a run, `i < l` in the first interval or `1024 + i` in the second.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem run_mem_cases {x : Site} {l : ℕ} {p : Site} (hp : p ∈ avIvl x l ∪ avIvl (sh x) l) :
    (∃ i, i < l ∧ p.val = (x.val + i) % 2049) ∨ (∃ i, i < l ∧ p.val = (x.val + 1024 + i) % 2049) := by
  rcases Finset.mem_union.1 hp with h | h
  · exact Or.inl (mem_avIvl.1 h)
  · obtain ⟨i, hi, hv⟩ := mem_avIvl.1 h
    have hs : (sh x).val = (x.val + 1024) % 2049 := rfl
    refine Or.inr ⟨i, hi, ?_⟩
    rw [hv, hs]
    omega

theorem antipodal_kids_two_runs {x : Site} {l : ℕ} (hl : l ≤ 511) {p p' : Site} {b b' : Bool}
    (h : step p' b' = sh (step p b)) (hp : p ∈ avIvl x l ∪ avIvl (sh x) l)
    (hp' : p' ∈ avIvl x l ∪ avIvl (sh x) l) : False := by
  have hx := x.isLt
  have hpp := p.isLt
  have hpp' := p'.isLt
  have hoff := antipodal_parent_offsets p p' b b' h
  rcases run_mem_cases hp with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩ <;>
    rcases run_mem_cases hp' with ⟨j, hj, hw⟩ | ⟨j, hj, hw⟩ <;> omega

#print axioms antipodal_kids_two_runs
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
