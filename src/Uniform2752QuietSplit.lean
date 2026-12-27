import Uniform2752QuietCover

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): two finite-product identities used to read the cover of a witness support as a product of group measures.
Statement first. `prod_split`: if every slot `h` lies in `Sg`, or is `h1 m`, or is `h2 m` for some `m ∈ Mp`, and these are pairwise
distinct (`h1`, `h2` injective on `Mp`, disjoint from each other and from `Sg`), then
`∏ h, W h = (∏ h ∈ Sg, W h) * ∏ m ∈ Mp, (W (h1 m) * W (h2 m))`.
`choice_sum`: for `d : P` and `g : K → P → ℚ`, the sum over prefix choices that are free on `Mp` and equal `d` elsewhere is
`∑ c ∈ piFinset (fun m => if m ∈ Mp then univ else {d}), ∏ m ∈ Mp, g m (c m) = ∏ m ∈ Mp, ∑ p, g m p`.
The hypotheses are jointly satisfiable (for example `Sg = univ`, `Mp = ∅`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {H K P : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype P]

theorem prod_split (Sg : Finset H) (Mp : Finset K) (h1 h2 : K → H) (W : H → ℚ)
    (hpart : ∀ h, h ∈ Sg ∨ (∃ m ∈ Mp, h = h1 m) ∨ (∃ m ∈ Mp, h = h2 m))
    (hi1 : ∀ m ∈ Mp, ∀ m' ∈ Mp, h1 m = h1 m' → m = m')
    (hi2 : ∀ m ∈ Mp, ∀ m' ∈ Mp, h2 m = h2 m' → m = m')
    (hd1 : ∀ m ∈ Mp, ∀ j ∈ Sg, h1 m ≠ j) (hd2 : ∀ m ∈ Mp, ∀ j ∈ Sg, h2 m ≠ j)
    (hd12 : ∀ m ∈ Mp, ∀ m' ∈ Mp, h1 m ≠ h2 m') :
    ∏ h, W h = (∏ h ∈ Sg, W h) * ∏ m ∈ Mp, (W (h1 m) * W (h2 m)) := by
  have hI1 : Set.InjOn h1 (↑Mp : Set K) := fun m hm m' hm' e => hi1 m hm m' hm' e
  have hI2 : Set.InjOn h2 (↑Mp : Set K) := fun m hm m' hm' e => hi2 m hm m' hm' e
  have hU : (univ : Finset H) = Sg ∪ (Mp.image h1 ∪ Mp.image h2) := by
    ext h
    simp only [mem_univ, mem_union, mem_image, true_iff]
    rcases hpart h with h0 | ⟨m, hm, e⟩ | ⟨m, hm, e⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨m, hm, e.symm⟩)
    · exact Or.inr (Or.inr ⟨m, hm, e.symm⟩)
  have hD1 : Disjoint (Mp.image h1) (Mp.image h2) := by
    rw [Finset.disjoint_left]
    intro h hh1 hh2
    obtain ⟨m, hm, e⟩ := mem_image.mp hh1
    obtain ⟨m', hm', e'⟩ := mem_image.mp hh2
    exact hd12 m hm m' hm' (e.trans e'.symm)
  have hD2 : Disjoint Sg (Mp.image h1 ∪ Mp.image h2) := by
    rw [Finset.disjoint_left]
    intro h hS hh
    rcases mem_union.mp hh with hh | hh
    · obtain ⟨m, hm, e⟩ := mem_image.mp hh
      exact hd1 m hm h hS e
    · obtain ⟨m, hm, e⟩ := mem_image.mp hh
      exact hd2 m hm h hS e
  rw [hU, prod_union hD2, prod_union hD1, prod_image hI1, prod_image hI2, prod_mul_distrib]
  ring

theorem choice_sum (Mp : Finset K) (d : P) (g : K → P → ℚ) :
    ∑ c ∈ Fintype.piFinset (fun m : K => if m ∈ Mp then (univ : Finset P) else {d}),
        ∏ m ∈ Mp, g m (c m) = ∏ m ∈ Mp, ∑ p, g m p := by
  have hl : ∀ x : K → P, ∏ i, (if i ∈ Mp then g i (x i) else 1) = ∏ i ∈ Mp, g i (x i) := by
    intro x
    rw [prod_ite_mem, univ_inter]
  have hr : ∀ i : K, ∑ j ∈ (if i ∈ Mp then (univ : Finset P) else {d}),
      (if i ∈ Mp then g i j else 1) = if i ∈ Mp then ∑ p, g i p else 1 := by
    intro i
    by_cases hi : i ∈ Mp <;> simp [hi]
  have := Finset.prod_univ_sum (fun i : K => if i ∈ Mp then (univ : Finset P) else {d})
    (fun i j => if i ∈ Mp then g i j else 1)
  simp only [hr, hl] at this
  rw [prod_ite_mem, univ_inter] at this
  exact this.symm

#print axioms prod_split
#print axioms choice_sum
end
end Uniform2754.ChainDetailed.Product
