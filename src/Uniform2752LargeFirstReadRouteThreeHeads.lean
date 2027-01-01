import Uniform2752LargeFirstReadRouteThreeLists

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Reentry.LargePort.Donor Reentry.LargePort.FirstCover.Tariff
open Uniform2752InteriorBandSieveUpperRef (upperRef)
namespace Column

variable {X : Type} [Fintype X] [DecidableEq X] {q r : ℕ}
local notation "Y" => Bundle (firstPlan q r)

theorem triple_heads (k : Fin 3) (D : Finset (List Arc)) (j z : ℕ)
    (sub : D ⊆ allowedThree k j z)
    (F : ∀ xs, Finset (Fin ((firstPlan q r).len xs) → Small.Marker))
    (U : Finset Y) (le : D.sigma F ⊆ U) (site : Y → Finset X)
    (fee : Y → ℚ) (p d : X → ℚ) (e : X → X → ℚ) (H : ℚ)
    (nd : ∀ x, 0 ≤ d x) (off : ∀ y ∈ U, y ∉ D.sigma F → fee y = 0)
    (cost : ∀ y ∈ D.sigma F, 0 ≤ fee y * plain p (site y) ∧
      fee y * plain p (site y) ≤ (Small.fallNat r 3 : ℚ) / 2048^3)
    (cap : ∀ y ∈ D.sigma F, ∀ S, assignCost e S (site y) ≤ ∏ x ∈ S, d x)
    (front : ((upperRef q r (6-k.val-j) true (FirstBooks.K q)).getD z 0 : ℚ) / SCALE ≤ H) :
    namedHeads U site fee p e H d := by
  intro S
  rw [← sum_subset le (fun y hy out => by rw [off y hy out,zero_mul,zero_mul])]
  have bound := triple_lists k D j z sub F (fun y => fee y * plain p (site y))
    (fun y hy => (cost y hy).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bound.trans front)
    (prod_nonneg fun _ _ => nd _))
  rw [sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (cap y hy S) (cost y hy).1

#print axioms triple_heads
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
