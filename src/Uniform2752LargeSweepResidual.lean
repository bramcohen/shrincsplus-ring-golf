import Uniform2752LargeSweepTails
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A monomial pays for all its sites, including sites which donate.
Only selected tails from that monomial are allowed. -/
def acquire (coeff : Finset X → ℚ) (base : X → ℚ) (J : Finset X) :=
  ∑ U : Finset X, if J ⊆ U then coeff U * ∏ x ∈ U, base x else 0

def residual (R : Finset X) (f : R → Option X) : Finset X :=
  R.filter fun y => ∀ hy : y ∈ R, f ⟨y,hy⟩ = none

def edges (edge : X → X → ℚ) (R : Finset X) (f : R → Option X) :=
  ∏ y : R, choice (fun _ => 1) (fun x z => edge x z.val) y (f y)

/-- Unmatched destinations remain available to earlier roots. -/
theorem residual_prod (R : Finset X) (f : R → Option X) (base : X → ℚ) :
    ∏ y ∈ residual R f, base y =
      ∏ y : R, choice (fun z => base z.val) (fun _ _ => 1) y (f y) := by
  classical
  unfold residual
  rw [prod_filter,← prod_attach]
  change ∏ y ∈ R.attach, _ = ∏ y ∈ R.attach, _
  refine prod_congr rfl fun y _ => ?_
  have iff : (∀ hy : y.val ∈ R, f ⟨y.val,hy⟩ = none) ↔ f y = none :=
    ⟨fun h => h y.property,fun h _ => h⟩
  rw [if_congr iff rfl rfl]
  cases f y <;> simp [choice]

theorem edge_product (R : Finset X) (f : R → Option X) (base : X → ℚ) (edge : X → X → ℚ) :
    edges edge R f * (∏ y ∈ residual R f, base y) =
      ∏ y : R, choice (fun z => base z.val) (fun x z => edge x z.val) y (f y) := by
  rw [edges,residual_prod,← prod_mul_distrib]
  refine prod_congr rfl fun y _ => ?_
  cases f y <;> simp [choice]

#print axioms edge_product
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
