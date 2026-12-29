import Uniform2752InteriorBandShortEntry
import Uniform2752InteriorBandAgeSort
import Uniform2752InteriorBandAgeMass

/-! The remnant and age data select the bins that can pay for a
physical completion. Each bin determines at most one remnant. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

def hits {n : ℕ} (k : BinKey) (R : Finset Arc) (g : Fin n → Fin 3) :=
  R.image index = k.1.toFinset ∧ List.Perm (ageList g) k.2.1 ∧ mult k.2.1 = k.2.2.1

theorem hits_pick {n : ℕ} {R : Finset Arc} {p : Pick n} (h : Deletes R p)
    (valid : p.1 ⊆ arcs) : hits (shortKey p.1 (univ.image p.2)) R (code p).1 := by
  have sub : univ.image p.2 ⊆ p.1 := image_subset_iff.mpr fun i _ => h.sub i
  have inside : ∀ x ∈ univ.image p.2, interior x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.inside i
  exact ⟨by rw [← h.rest]; exact (rest_set valid sub inside).symm,
    (age_order h valid).symm.trans (sorted_perm _).symm,mult_perm (sorted_perm _)⟩

theorem remnant_unique {R S : Finset Arc} (r : R ⊆ arcs) (s : S ⊆ arcs)
    (eq : R.image index = S.image index) : R = S := by
  have sub {A B : Finset Arc} (a : A ⊆ arcs) (b : B ⊆ arcs)
      (e : A.image index = B.image index) : A ⊆ B := by
    intro x hx
    have mem := mem_image_of_mem index hx
    rw [e] at mem
    obtain ⟨y,hy,ey⟩ := mem_image.mp mem
    rwa [← inject (b hy) (a hx) ey]
  exact Subset.antisymm (sub r s eq) (sub s r eq.symm)

#print axioms hits_pick
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
