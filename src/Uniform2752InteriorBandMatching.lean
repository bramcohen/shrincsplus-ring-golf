import Uniform2752InteriorBandDiscount
import Uniform2752InteriorBandLabels

/-! Sum assignments over matching configurations and apply the root
selection inequalities. The physical comparison must supply the label
order, prefix exclusions, and the factorization of each priced term. -/

namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
  {M : Model ι ρ} {H H' : ρ → ℚ} {P Q : ι → ℚ}

/-- The factor outside the label choices. A matched head has
already paid its excess here. -/
def excess (M : Model ι ρ) (I : Finset ρ) (c : ρ → Conf ι) : ℚ :=
  ∏ t ∈ I, (M.κ t (c t).1 * ∏ y, M.edge ((c t).2 y) y)

def basic (M : Model ι ρ) (I : Finset ρ) (b : ι → ℚ) (c : ρ → Conf ι) (y : ι) : ℚ :=
  if ∀ t ∈ I, (c t).2 y = none then b y / M.B else 1

/-- Give the assignment order as an enumeration of exactly the sites
present in this configuration. -/
structure Assignment (M : Model ι ρ) (I : Finset ρ) (b : ι → ℚ) (Λ : Type)
    [Fintype Λ] where
  order : (ρ → Conf ι) → Labels.Order Λ
  valid : ∀ c, M.ok I c → (order c).Valid
  site : ∀ c, M.ok I c → Fin (order c).length ≃ ↥(M.U I c)
  charge : ∀ c (hc : M.ok I c) (i : Fin (order c).length),
    (order c).c i.val = M.basic I b c (site c hc i).val

variable {I : Finset ρ} {b : ι → ℚ}

def Assignment.amount (a : M.Assignment I b Λ) : ℚ :=
  ∑ c ∈ univ.filter (M.ok I), M.excess I c * (a.order c).amount

def Assignment.priced (a : M.Assignment I b Λ) : ℚ :=
  ∑ c ∈ univ.filter (M.ok I), M.excess I c * (a.order c).price

theorem Assignment.priced_eq (a : M.Assignment I b Λ) : a.priced = M.total I b := by
  refine sum_congr rfl fun c hc => ?_
  have ok := (mem_filter.mp hc).2
  change M.excess I c * (a.order c).price = M.excess I c * ∏ y ∈ M.U I c, M.basic I b c y
  congr 1
  rw [Labels.Order.price, ← Fin.prod_univ_eq_prod_range, ← prod_coe_sort (M.U I c) (M.basic I b c)]
  exact Fintype.prod_equiv (a.site c ok) (fun i => (a.order c).c i.val)
    (fun y => M.basic I b c y.val) (a.charge c ok)

theorem Assignment.compare (a : M.Assignment I b Λ) (q0 : 0 < Fintype.card Λ)
    (h : M.Hyp H P) : a.amount ≤ M.total I b := by
  rw [← a.priced_eq]
  refine sum_le_sum fun c hc => ?_
  refine mul_le_mul_of_nonneg_left (Labels.Order.bound (a.valid c (mem_filter.mp hc).2) q0) ?_
  exact prod_nonneg fun t _ => mul_nonneg (h.κ0 t _) (prod_nonneg fun _ _ => edge_nonneg h _ _)

theorem Assignment.bound (a : M.Assignment I b Λ) (q0 : 0 < Fintype.card Λ)
    (h : M.Hyp H P) (nonneg : ∀ s, 0 ≤ Q s) (le : ∀ s, Q s ≤ P s)
    (drop : ∀ t, M.Discount H H' P Q t)
    (b0 : ∀ y, 0 ≤ b y) (budget : ∀ y, b y + ∑ t ∈ I, M.Δ t y ≤ Q y) :
    a.amount ≤ (∏ t ∈ I, H' t) * ∏ y ∈ M.Y, Q y / M.B :=
  (a.compare q0 h).trans (elim (h.discount nonneg le drop) I b b0 budget)

#print axioms Assignment.priced_eq
#print axioms Assignment.bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
