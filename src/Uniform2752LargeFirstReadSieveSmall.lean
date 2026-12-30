import Uniform2752LargeFirstReadSievePurchase
import Uniform2752InteriorBandSmallSum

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

namespace Column

theorem small_weighted {X : Type} [Fintype X] {k z : ℕ}
    (w : X → ℚ) (edge : Fin z → X → ℚ)
    (w0 : ∀ x, 0 ≤ w x) (e0 : ∀ i x, 0 ≤ edge i x)
    (F : Finset (Fin k → X)) (R : ℚ) (u : Fin z → ℚ)
    (freeCap : ∑ x, w x ≤ 3 * R)
    (namedCap : ∀ i, ∑ x, w x * edge i x ≤ (3 * 1024) * u i)
    (price : ℚ) (nn : 0 ≤ price) (c : ℕ) :
    (∑ p ∈ F, price * (∏ a, w (p a) / ((c-8*a.val : ℕ) : ℚ)) *
      (∑ e : Fin z ↪ Fin k, ∏ j, edge j (p (e j)))) ≤
    price / ↑(∏ j ∈ range k, (c-8*j)) *
      (k.descFactorial z * ((3*R)^(k-z) * (3*1024)^z)) * ∏ j, u j := by
  have bound := Small.small_bound w edge w0 e0 F R u freeCap namedCap
  let D : ℚ := ↑(∏ j ∈ range k, (c-8*j))
  have eq : (∏ a : Fin k, ((c-8*a.val : ℕ) : ℚ)) = D := by
    unfold D
    rw [Nat.cast_prod]
    exact (Fin.prod_univ_eq_prod_range (fun a => ((c-8*a : ℕ) : ℚ)) k)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left bound
    (div_nonneg nn (show 0 ≤ D from Nat.cast_nonneg _))).trans (le_of_eq (by unfold D; ring)))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [prod_div_distrib,eq,mul_sum,mul_sum]
  exact le_of_eq (sum_congr rfl fun e _ => by unfold Small.cost; ring)

#print axioms small_weighted
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
