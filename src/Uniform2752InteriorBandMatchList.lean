import Uniform2752InteriorBandMatchSum
import Uniform2752InteriorBandMatchPlan

/-! Compare a single assignment to the product of its nonhead
charges. A selected head uses its forced label with weight one. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
open Finset Labels
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (a : M.Assignment I b Λ)

omit [Fintype ι] in
theorem nonheads {c : ρ → Conf ι} (hc : M.ok I c) (l : Fin (a.order c).length → Λ)
    (A : Finset ι) (f : ι → ℚ) (pos : ∀ y, 0 ≤ f y)
    (step : ∀ i : Fin (a.order c).length,
      (if (a.site c hc i).val ∈ A then 1 else f (a.site c hc i).val) ≤
        (a.order c).w i.val (pre l i.val i.isLt.le) (l i)) :
    ∏ y ∈ M.U I c \ A, f y ≤ a.history c l := by
  let g := fun y => if y ∈ A then (1:ℚ) else f y
  have e : ∏ y ∈ M.U I c \ A, f y = ∏ y ∈ M.U I c, g y := by
    have set : M.U I c \ A = (M.U I c).filter fun y => y ∉ A := by ext; simp
    rw [set,prod_filter]
    simp only [ite_not,g]
  rw [e,← prod_coe_sort (M.U I c) g,← Fintype.prod_equiv (a.site c hc)
    (fun i => g (a.site c hc i).val) (fun y => g y.val) (fun _ => rfl)]
  unfold history chain
  exact prod_le_prod (fun i _ => by unfold g; split; exact zero_le_one; exact pos _) (fun i _ => step i)

#print axioms nonheads
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
