import Uniform2752InteriorBandGroup

/-! Highest occupied weight class, defaulting to the least class
for the empty monomial. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset
set_option autoImplicit false

def active (K : Counts) := univ.filter fun i => 0 < K i

noncomputable def peak (K : Counts) := (active K).sup id

theorem peak_top (K : Counts) : top (peak K) K := by
  by_cases h : (active K).Nonempty
  · left
    have mem : peak K ∈ active K := by
      rw [peak,← sup'_eq_sup h]
      obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' h id
      rw [e]
      exact hi
    refine ⟨(mem_filter.mp mem).2,fun i lt => ?_⟩
    by_contra ne
    exact (not_le.mpr lt) (le_sup (f := id)
      (mem_filter.mpr ⟨mem_univ i,Nat.pos_of_ne_zero ne⟩))
  right
  intro i
  by_contra ne
  exact h ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero ne⟩⟩

#print axioms peak_top
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
