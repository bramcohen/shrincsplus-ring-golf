import Uniform2752InteriorBandMatchPlan

/-! Separate the selected edges from the monomial factors. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan.Sources
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ : Type} [LinearOrder ρ] {M : Model ι ρ} {I : Finset ρ}
    {p : M.Plan I} (s : p.Sources)

theorem at_head {A : Finset ι} (sub : A ⊆ s.heads) (y : ι) :
    ∏ t ∈ I, M.edge ((s.config A t).2 y) y =
      if y ∈ A then M.δ (s.tail y) y / M.B else 1 := by
  by_cases hy : y ∈ A
  · obtain ⟨t,ht,r,_⟩ := s.source _ (sub hy)
    rw [prod_eq_single_of_mem t ht]
    · simp [config,hy,r,edge]
    intro u _ ne
    simp [config,r,Ne.symm ne,edge]
  simp [config,hy,edge]

theorem free_iff {A : Finset ι} (sub : A ⊆ s.heads) (y : ι) :
    (∀ t ∈ I, (s.config A t).2 y = none) ↔ y ∉ A := by
  rw [← s.used sub y]
  simp

theorem excess_eq [Fintype ι] {A : Finset ι} (sub : A ⊆ s.heads) :
    M.excess I (s.config A) = (∏ t ∈ I, M.κ t (p.terms t)) *
      ∏ y ∈ A, M.δ (s.tail y) y / M.B := by
  rw [excess,prod_mul_distrib,prod_comm (s := I) (t := univ)]
  simp only [s.at_head sub,prod_ite_mem,univ_inter]
  rfl

#print axioms excess_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan.Sources
