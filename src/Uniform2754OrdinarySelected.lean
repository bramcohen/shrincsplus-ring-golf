import Uniform2754OrdinaryReplayAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
variable {H X : Type} [DecidableEq H]

def record (s : H → ℕ) (U : Finset H) (h : ℕ) := fun j => if j ∈ U then h else s j

/-- The numerical recurrence needs only the scores of selected contributors.
    The actual path population is absent from this definition. -/
def priceTree (rule : ℕ → ℕ → Move) (B : Finset H → (H → ℕ) → ℚ) :
    ℕ → ℕ → Finset H → ℕ → Finset H → (H → ℕ) → ℚ
  | 0,_,_,_,V,s => B V s
  | n+1,h,S,k,V,s =>
    if k=0 then B V s else
    match rule h k with
    | .stop => B V s
    | .draw =>
      ∑ i ∈ S, ∑ j ∈ levels.filter (fun j => 0 < j ∧ j ≤ h),
        ((min j k : ℕ):ℚ)/k * priceTree rule B n h (S.erase i) (k-j) (insert i V)
          (record s {i} j)
    | .split c =>
      if k ≤ c*h then
        ∑ U ∈ S.powerset.filter (fun U => U.card ≤ c),
          if k ≤ U.card*h then B (V ∪ U) (record s U h)
          else priceTree rule B n (lower h) (S \ U) (k-U.card*h) (V ∪ U) (record s U h)
      else B V s

structure ValidGroup (A : X → H → ℕ → Prop) (D : Finset H) (W : Finset X)
    (S V : Finset H) (P : Finset X) (s : H → ℕ) : Prop where
  unused : Disjoint S V
  free : S ∪ V ⊆ D
  subset : P ⊆ W
  positive : ∀ j ∈ V, 0 < s j
  hit : ∀ x ∈ P,∀ j ∈ V,A x j (s j)

variable {A : X → H → ℕ → Prop} {D S V U : Finset H} {W P R : Finset X} {s : H → ℕ}
theorem ValidGroup.select (v : ValidGroup A D W S V P s)
    (u : U ⊆ S) (r : R ⊆ P) {h : ℕ} (pos : 0 < h)
    (m : ∀ x ∈ R,∀ i ∈ U,A x i h) :
    ValidGroup A D W (S \ U) (V ∪ U) R (record s U h) := by
  refine ⟨?_,?_,r.trans v.subset,?_,?_⟩
  · apply disjoint_left.mpr
    intro j a b
    obtain ⟨sj,nj⟩ := mem_sdiff.mp a
    exact (mem_union.mp b).elim (disjoint_left.mp v.unused sj) nj
  · intro j a
    apply v.free
    simp only [mem_union,mem_sdiff] at a ⊢
    grind
  · intro j a
    unfold record
    split
    · exact pos
    next no => exact v.positive j ((mem_union.mp a).resolve_right no)
  intro x hx j a
  unfold record
  split
  · exact m x hx j ‹_›
  next no => exact v.hit x (r hx) j ((mem_union.mp a).resolve_right no)

theorem priceTreeBound (rule : ℕ → ℕ → Move) (F : Finset X → Finset H → ℚ)
    (B : Finset H → (H → ℕ) → ℚ) (scale : ℚ)
    (endPrice : ∀ S V P s,ValidGroup A D W S V P s → F P V ≤ scale * B V s)
    (n h k : ℕ) (v : ValidGroup A D W S V P s) :
    groupPrice rule A F n h S k V P ≤ scale * priceTree rule B n h S k V s := by
  induction n generalizing h k S V P s with
  | zero => exact endPrice _ _ _ _ v
  | succ n ih =>
    rw [groupPrice,priceTree]
    by_cases z : k=0
    · simp only [if_pos z];exact endPrice _ _ _ _ v
    rw [if_neg z,if_neg z]
    cases rule h k with
    | stop => exact endPrice _ _ _ _ v
    | draw =>
      simp only [mul_sum]
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [mul_left_comm scale]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply ih
      have a := v.select (singleton_subset_iff.mpr hi)
        (filter_subset (fun x => A x i j) P) (mem_filter.mp hj).2.1
        (fun x hx y hy => by rw [mem_singleton.mp hy]; exact (mem_filter.mp hx).2)
      simpa only [sdiff_singleton_eq_erase,union_singleton] using a
    | split c =>
      simp only
      by_cases cap : k ≤ c*h
      · simp only [if_pos cap,mul_sum]
        apply sum_le_sum
        intro U hu
        have pos : 0 < h := by
          by_contra! no
          simp [show h=0 by omega,z] at cap
        have a := v.select (mem_powerset.mp (mem_filter.mp hu).1)
          (filter_subset (fun x => ∀ i ∈ U,A x i h) P) pos
          (fun x hx => (mem_filter.mp hx).2)
        split
        · exact endPrice _ _ _ _ a
        exact ih _ _ a
      simp only [if_neg cap]
      exact endPrice _ _ _ _ v
#print axioms priceTreeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
