import Uniform2752InteriorBandSmallCells

/-! A stable date order on a list. Earlier dates take precedence,
then the list position breaks ties. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace ByDate
variable {k : ℕ} (date : Fin k → ℕ)

def before (i j : Fin k) := date i < date j ∨ (date i = date j ∧ i.val < j.val)

def prior (i : Fin k) := univ.filter fun j => before date j i

theorem strict {i j : Fin k} (le : before date i j) : prior date i ⊂ prior date j := by
  unfold before at le
  constructor
  · intro a ha
    have left : before date a i := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold before at left ⊢
    omega
  intro sub
  have mem : i ∈ prior date j := mem_filter.mpr ⟨mem_univ _,le⟩
  have bad := (mem_filter.mp (sub mem)).2
  simp [before] at bad

def rank (i : Fin k) : Fin k :=
  ⟨(prior date i).card,by
    have sub : prior date i ⊂ univ :=
      ⟨subset_univ _,fun h => by
        have bad := (mem_filter.mp (h (mem_univ i))).2
        simp [before] at bad⟩
    simpa using card_lt_card sub⟩

theorem lt_iff (i j : Fin k) : rank date i < rank date j ↔ before date i j := by
  have forward {a b : Fin k} (h : before date a b) : rank date a < rank date b :=
    card_lt_card (strict date h)
  refine ⟨fun lt => ?_,forward⟩
  by_contra h
  have ne : i ≠ j := fun eq => by subst j; exact lt_irrefl _ lt
  have rev : before date j i := by unfold before at *; omega
  exact lt_asymm lt (forward rev)

def order : Fin k ≃ Fin k := Equiv.ofBijective (rank date)
  (Finite.injective_iff_bijective.mp (by
    intro i j eq
    have no := mt (lt_iff date i j).mpr (not_lt.mpr eq.ge)
    have no' := mt (lt_iff date j i).mpr (not_lt.mpr eq.le)
    unfold before at no no'
    omega))

theorem sorted (i j : Fin k) (lt : date i < date j) : order date i < order date j :=
  (lt_iff date i j).mpr (Or.inl lt)

#print axioms sorted
#print axioms order
end ByDate
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
