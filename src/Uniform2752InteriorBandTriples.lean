import Uniform2752InteriorBandArcs

/-! The three complete triples. The finite check only considers a
left endpoint, an interior arc and a right endpoint. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
set_option maxRecDepth 8000

def triples : Finset (List Arc) :=
  {[(0,0),(1,1),(1,2)], [(1,0),(1,1),(0,1)], [(1,0),(1,1),(1,2)]}

theorem triple_test :
    ∀ x ∈ arcs.filter (fun x => lo x = 0), ∀ z ∈ arcs.filter (fun z => hi z = 128),
    ∀ y ∈ arcs, (hi x < lo z ∧ 0 < lo y ∧ lo y ≤ hi x ∧ lo z ≤ hi y ∧ hi y < 128) →
      [x,y,z] ∈ triples := by
  decide +kernel

theorem full_three {x y z : Arc} (h : Enumerated [x,y,z])
    (full : ∀ n < 128, n ∈ covered [x,y,z].toFinset) :
    [x,y,z] ∈ triples := by
  obtain ⟨front,rest⟩ := List.pairwise_cons.mp h.increasing
  have xy : lo x < lo y ∧ hi x < hi y := front y (by simp)
  have yz : lo y < lo z ∧ hi y < hi z := (List.pairwise_cons.mp rest).1 z (by simp)
  have prior : hi x < lo z := h.prior ⟨0,by simp⟩ ⟨1,by simp⟩ ⟨2,by simp⟩
    (by change (0 : ℕ) < 1; decide) (by change (1 : ℕ) < 2; decide)
  have cov : ∀ n < 128, (lo x ≤ n ∧ n < hi x) ∨ (lo y ≤ n ∧ n < hi y) ∨
      (lo z ≤ n ∧ n < hi z) := by
    intro n hn
    simpa [covered,cells] using full n hn
  have endZ : hi z ≤ 128 := min_le_left _ _
  have first := cov 0 (by decide)
  have last := cov 127 (by decide)
  have bridge := cov (hi x) (by omega)
  have bridge' := cov (hi y) (by omega)
  exact triple_test x (mem_filter.mpr ⟨h.valid x (by simp),by omega⟩)
    z (mem_filter.mpr ⟨h.valid z (by simp),by omega⟩) y (h.valid y (by simp))
    ⟨prior,by omega,by omega,by omega,by omega⟩

theorem triples_full : ∀ xs ∈ triples, xs.length = 3 ∧
    ∀ n ∈ range 128, n ∈ covered xs.toFinset := by
  decide +kernel

theorem triple_iff {xs : List Arc} (h : Enumerated xs) :
    xs ∈ triples ↔ xs.length = 3 ∧ ∀ n ∈ range 128, n ∈ covered xs.toFinset := by
  refine ⟨triples_full xs,?_⟩
  rintro ⟨len,full⟩
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp len
  exact full_three h fun n hn => full n (mem_range.mpr hn)

#print axioms triple_iff
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
