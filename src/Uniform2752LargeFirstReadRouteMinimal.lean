import Uniform2752InteriorBandArcs

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem nonempty_arcs : ∀ x ∈ arcs, lo x < hi x := by decide +kernel

theorem Enumerated.minimal {xs : List Arc} (h : Enumerated xs) : Minimal xs.toFinset := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
  let before := univ.filter (fun j : Fin xs.length => j < i)
  let z := before.sup fun j => hi (xs.get j)
  have inc := List.pairwise_iff_get.mp h.increasing
  have good (j : Fin xs.length) : lo (xs.get j) < hi (xs.get j) :=
    nonempty_arcs _ (h.valid _ (List.get_mem _ j))
  have below : z < hi (xs.get i) := by
    have pos : 0 < hi (xs.get i) := Nat.zero_lt_of_lt (good i)
    apply lt_of_le_of_lt _ (Nat.sub_lt pos (by decide : 0 < 1))
    refine Finset.sup_le fun j hj => ?_
    have le := (inc j i (mem_filter.mp hj).2).2
    omega
  refine ⟨max (lo (xs.get i)) z,mem_Ico.mpr
    ⟨le_max_left _ _,max_lt (good i) below⟩,?_⟩
  intro y hy hit
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
  obtain ⟨le,lt⟩ := mem_Ico.mp hit
  rcases lt_trichotomy j i with prior|same|later
  · have old : hi (xs.get j) ≤ z := le_sup (f := fun a => hi (xs.get a))
      (mem_filter.mpr ⟨mem_univ _,prior⟩)
    omega
  · rw [same]
  have left := (inc i j later).1
  have right : z < lo (xs.get j) := by
    apply lt_of_le_of_lt _ (Nat.sub_lt (Nat.zero_lt_of_lt left) (by decide : 0 < 1))
    refine Finset.sup_le fun k hk => ?_
    have old := h.prior k i j (mem_filter.mp hk).2 later
    omega
  omega

#print axioms Enumerated.minimal
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
