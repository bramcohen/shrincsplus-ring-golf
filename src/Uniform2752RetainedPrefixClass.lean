import Uniform2752RetainedPrefixPool

/-! Any name in the pool is witnessed by a complete record, with
the same history of labels and the same set of possible records. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {I X : Type} [DecidableEq X] {n q : ℕ}
    (a : Fin n → Request I (Fin q) X) (D : Finset I)

theorem seen_eq (t : ℕ) (i j : I)
    (same : ∀ r : Fin n, r.val < t → (a r).pick j = (a r).pick i) :
    seen a D t j = seen a D t i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have old := ih (fun r hr => same r (by omega))
    rw [seen,seen]
    by_cases h : t < n
    · simp only [dif_pos h,old,same ⟨t,h⟩ (by simp)]
    simp only [dif_neg h,old]

theorem pool_witness (t : Fin n) (i : I) (l : Fin q) (hl : l ∈ pool a D t i) :
    ∃ j ∈ D, (a t).pick j = l ∧ seen a D t.val j = seen a D t.val i := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp hl
  obtain ⟨mem,same⟩ := (seen_mem a D t.val i j).mp hj
  exact ⟨j,mem,eq,seen_eq a D t.val i j same⟩

#print axioms pool_witness
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
