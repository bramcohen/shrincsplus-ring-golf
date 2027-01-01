import Uniform2752LargeFirstReadRootFibre
import Uniform2752LargeFirstReadRootLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y : Type} [DecidableEq X] [Fintype X]

/-- Charge a menu once, retaining every choice in each site fibre. -/
theorem acquire_menu (D : Finset Y) (site : Y → Finset X) (fee : Y → ℚ)
    (p : X → ℚ) (J : Finset X) :
    acquire (menuCoefficient D site fee) p J =
      ∑ y ∈ D, if J ⊆ site y then fee y * plain p (site y) else 0 := by
  let g (y : Y) := if J ⊆ site y then fee y * plain p (site y) else 0
  have sub (y : Y) (_ : y ∈ D) : site y ∈ (univ : Finset (Finset X)) := mem_univ _
  have parts := sum_fiberwise_of_maps_to sub g
  refine Eq.trans ?_ parts
  refine sum_congr rfl fun U _ => ?_
  unfold menuCoefficient
  split
  next yes =>
    rw [sum_mul]
    refine sum_congr rfl fun y hy => ?_
    simp only [g,(mem_filter.mp hy).2,yes,if_true,plain]
  next no =>
    symm
    refine sum_eq_zero fun y hy => ?_
    simp only [g,(mem_filter.mp hy).2,no,if_false]

def menuRoot (D : Finset Y) (site : Y → Finset X) (fee : Y → ℚ)
    (edge : X → X → ℚ) (a : X → ℚ) (H : ℚ)
    (nn : ∀ y ∈ D, 0 ≤ fee y) (he : ∀ x z, 0 ≤ edge x z)
    (ha : ∀ x, 0 ≤ a x) (hh : 0 ≤ H) : Root X where
  coeff := menuCoefficient D site fee
  edge := edge
  a := a
  H := H
  hc := menu_nn D site fee nn
  hd := he
  ha := ha
  hh := hh

#print axioms acquire_menu
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
