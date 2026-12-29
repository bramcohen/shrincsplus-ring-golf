import Uniform2752InteriorBandMatchExcess

/-! Expand a fixed label assignment over the possible excess
edges. Every term appears once, even if some edge rates vanish. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan.Sources
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ : Type} [LinearOrder ρ] {M : Model ι ρ} {I : Finset ρ}
    {p : M.Plan I} (s : p.Sources)

def charge (y : ι) := if y ∈ s.heads then M.δ (s.tail y) y / M.B else 0

theorem expand [Fintype ι] (b : ι → ℚ) :
    (∏ t ∈ I, M.κ t (p.terms t)) * ∏ y ∈ p.present, (s.charge y + b y) =
      ∑ A ∈ s.heads.powerset, M.excess I (s.config A) * ∏ y ∈ p.present \ A, b y := by
  rw [prod_add,mul_sum]
  have sub : s.heads.powerset ⊆ p.present.powerset :=
    fun _ h => mem_powerset.mpr ((mem_powerset.mp h).trans s.sub)
  rw [← sum_subset sub (f := fun A => (∏ t ∈ I, M.κ t (p.terms t)) *
    ((∏ y ∈ A, s.charge y) * ∏ y ∈ p.present \ A, b y)) ?_]
  · refine sum_congr rfl fun A h => ?_
    have ha := mem_powerset.mp h
    have eq : ∏ y ∈ A, s.charge y = ∏ y ∈ A, M.δ (s.tail y) y / M.B :=
      prod_congr rfl fun y hy => if_pos (ha hy)
    rw [s.excess_eq ha,eq,mul_assoc]
  intro A _ out
  obtain ⟨y,mem,no⟩ := Finset.not_subset.mp (mt mem_powerset.mpr out)
  rw [prod_eq_zero mem (show s.charge y = 0 from if_neg no),zero_mul,mul_zero]

#print axioms expand
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan.Sources
