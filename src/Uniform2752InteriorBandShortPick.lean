import Uniform2752InteriorBandShortItem
import Uniform2752InteriorBandShortMass

/-! Identify a key and a payable item for each labelled short
deletion. The charge uses exactly its recorded length and column. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

def keys (n : ℕ) := binKeys.toFinset.filter fun k => k.2.1.length = n

theorem short_pick {n : ℕ} {R : Finset Arc} {p : Pick n} (h : Deletes R p)
    (valid : Large.Profile.Valid p.1) (small : p.1.card ≤ 5) (gap : (missing p.1).card ≤ 36)
    (keep : p.1.card = 3 → (missing p.1).card ≠ 0) (caps : List ℕ) :
    ∃ k ∈ keys n, hits k R (code p).1 ∧ k.2.2.2.1 = Large.Profile.col R ∧
      Family.premium p.1 = (k.2.2.2.2 : ℚ) / 91 ∧
      (p.1.card,(missing p.1).card,need caps p.1) ∈ menuOf caps k := by
  let E := univ.image p.2
  have inside : ∀ x ∈ E, interior x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.inside i
  have col : Large.Profile.col R = Large.Profile.col p.1 := by
    rw [← h.rest]
    exact Large.Profile.col_erase p.1 E inside
  obtain ⟨mem,item⟩ := item_mem valid small gap keep E caps
  obtain ⟨c,fee⟩ := key_fields valid E
  have hit := hits_pick h valid.2.1
  refine ⟨shortKey p.1 E,mem_filter.mpr ⟨List.mem_toFinset.mpr mem,?_⟩,
    hit,c.trans col.symm,fee,item⟩
  exact hit.2.1.length_eq.symm.trans List.length_ofFn

#print axioms short_pick
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
