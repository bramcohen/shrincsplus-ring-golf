import Mathlib

/-! ReaderFiniteClauses2752.md. Account for the empty fibre and split the missed set. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior.ClauseTail
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X Y : Type} (clause : X → Y → Prop)

def pick (i : X) : Option Y :=
  if h : ∃ y, clause i y then some h.choose else none

theorem pick_spec (i : X) :
    match pick clause i with
    | none => ¬ ∃ y, clause i y
    | some y => clause i y := by
  by_cases h : ∃ y, clause i y
  · rw [pick, dif_pos h]
    exact h.choose_spec
  · rw [pick, dif_neg h]
    exact h

def retained (keep : Y → Prop) : Option Y → Prop
  | none => False
  | some y => keep y

theorem retained_hit (keep : Y → Prop) (i : X)
    (hit : retained keep (pick clause i)) : ∃ y, clause i y ∧ keep y := by
  have spec := pick_spec clause i
  cases e : pick clause i with
  | none =>
    rw [e] at hit
    exact False.elim hit
  | some y =>
    rw [e] at hit spec
    exact ⟨y, spec, hit⟩

variable [Fintype X]

def discarded (keep : Y → Prop) (weight : X → ℚ) : ℚ :=
  ∑ p ∈ univ.image (pick clause),
    if retained keep p then 0 else
      ∑ i ∈ univ.filter (fun i => pick clause i = p), weight i

theorem bound (keep : Y → Prop) (weight : X → ℚ) (covered : X → Prop)
    (nonneg : ∀ i, 0 ≤ weight i)
    (hit : ∀ i y, clause i y → keep y → covered i) :
    (∑ i, if covered i then 0 else weight i) ≤ discarded clause keep weight := by
  calc
    _ ≤ ∑ i, if retained keep (pick clause i) then 0 else weight i := by
      apply sum_le_sum
      intro i _
      by_cases ok : retained keep (pick clause i)
      · obtain ⟨y, hy, hk⟩ := retained_hit clause keep i ok
        rw [if_pos ok, if_pos (hit i y hy hk)]
      · rw [if_neg ok]
        split
        · exact nonneg i
        · exact le_rfl
    _ = _ := by
      unfold discarded
      rw [← sum_fiberwise_of_maps_to (fun i =>
        mem_image_of_mem (pick clause) (s := univ) (a := i))]
      apply sum_congr rfl
      intro p _
      by_cases ok : retained keep p
      · rw [if_pos ok]
        apply sum_eq_zero
        intro i hi
        rw [(mem_filter.mp hi).2, if_pos ok]
      · rw [if_neg ok]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2, if_neg ok]

#print axioms pick_spec
#print axioms retained_hit
#print axioms bound
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior.ClauseTail

namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Finset
open scoped Classical
set_option autoImplicit false

theorem split_grid_card {X : Type} (E : Finset X) (B : ℕ) (δ : ℚ) (nn : 0 ≤ δ) :
    (E.card : ℚ) ≤ B + δ ↔
      ∃ L : Finset X, L ⊆ E ∧ L.card ≤ B ∧ ((E \ L).card : ℚ) ≤ δ := by
  constructor
  · intro cap
    by_cases h : E.card ≤ B
    · refine ⟨E,Subset.rfl,h,?_⟩
      simpa using nn
    · have le : B ≤ E.card := by omega
      obtain ⟨L,sub,sz⟩ := exists_subset_card_eq le
      refine ⟨L,sub,sz.le,?_⟩
      rw [card_sdiff_of_subset sub, sz, Nat.cast_sub le]
      exact sub_le_iff_le_add'.mpr cap
  · rintro ⟨L,sub,sz,rem⟩
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at rem
    exact (sub_le_iff_le_add'.mp rem).trans (add_le_add (Nat.cast_le.mpr sz) le_rfl)

#print axioms split_grid_card
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
