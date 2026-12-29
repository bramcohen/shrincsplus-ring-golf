import Uniform2752InteriorBandPhysicalErase

/-! A list of eligible large donors for each original large set.
The list can omit direct donors. Each assignment produces one
ordered deletion, with no multiplicity across different sets. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset BandSites Columns
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Menu where
  sets : Finset (Finset Arc)
  count : Finset Arc → ℕ
  arc : ∀ S, Fin (count S) → Arc
  inj : ∀ S ∈ sets, Function.Injective (arc S)
  member : ∀ S ∈ sets, ∀ i, arc S i ∈ S
  inside : ∀ S ∈ sets, ∀ i, interior (arc S i)

namespace Menu
variable (d : Menu) {n : ℕ}

def pack (S : Finset Arc) (e : Fin n ↪ Fin (d.count S)) : Pick n :=
  (S,fun i => d.arc S (e i))

def picks (n : ℕ) := d.sets.biUnion fun S => univ.image (d.pack (n := n) S)

theorem valid {p : Pick n} (hp : p ∈ d.picks n) : p.1 ∈ d.sets ∧ Deletes (restOf p) p := by
  obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
  obtain ⟨e,_,rfl⟩ := mem_image.mp hp
  exact ⟨hS,fun i => d.member S hS _, (d.inj S hS).comp e.injective,
    fun i => d.inside S hS _,rfl⟩

theorem expand (g : Pick n → ℚ) :
    ∑ p ∈ d.picks n, g p = ∑ S ∈ d.sets, ∑ e : Fin n ↪ Fin (d.count S), g (d.pack S e) := by
  unfold picks
  rw [sum_biUnion]
  · refine sum_congr rfl fun S hS => sum_image ?_
    intro e _ e' _ eq
    exact Function.Embedding.ext fun i => d.inj S hS (congrFun (Prod.mk.inj eq).2 i)
  intro S _ T _ h
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨e,_,rfl⟩ := mem_image.mp hp
  obtain ⟨f,_,eq⟩ := mem_image.mp hq
  exact h (congrArg Prod.fst eq.symm)

#print axioms expand
#print axioms valid
end Menu
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
