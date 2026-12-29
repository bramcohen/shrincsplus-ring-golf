import Uniform2752InteriorBandFirstLists

/-! Eliminate membership in an encoded monomial directly on its
large and small sites. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstLists
open Finset Large
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} {J : Finset ι} {n : ℕ} {x : ι → Arc} (a : FirstLists ι J x n)
  {A : Finset Arc}

theorem mon_live (seen : ι → Prop) (large : ∀ i ∈ a.fixed A, seen i)
    (q : Fin (a.k A) → Marker)
    (small : ∀ t, seen (a.enc.index (a.len A) (a.fixed A) q t)) :
    ∀ i ∈ a.mon A q, seen i := by
  classical
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact large i h
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
  exact small t

#print axioms mon_live
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstLists
