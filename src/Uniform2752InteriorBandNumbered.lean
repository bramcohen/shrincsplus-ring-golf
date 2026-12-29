import Uniform2752InteriorBandEncoded
import Uniform2752InteriorBandNumber

/-! First marker numbering in the physical layout. Each large
set is numbered on its own indices, followed by the linked list. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

variable {g : Family ι} {J : Finset ι} {n : ℕ} {x : ι → Arc}
  {a : Small.FirstLists ι J x n}

theorem Encoded.number (h : g.Encoded a) {rank : ι → ℕ} (tag : a.enc.Ranked rank)
    (bd : ∀ S ∈ a.sets, (a.fixed S).card ≤ n)
    (fixed : ∀ S ∈ a.sets, Set.BijOn rank (a.fixed S) (range (a.fixed S).card)) :
    ∀ m ∈ (g.layout w).model.Mon g.first, Set.BijOn rank m (range m.card) := by
  rw [h.mon_eq w]
  intro m hm
  obtain ⟨S,hS,p,_,rfl⟩ := a.cover hm
  exact a.enc.number (a.len S) p rank tag (a.sub S) (bd S hS) (fixed S hS)

#print axioms Encoded.number

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
