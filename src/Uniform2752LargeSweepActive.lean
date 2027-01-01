import Uniform2752LargeSweepCover
import Uniform2752LargeSweepPrices

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A physical slot may omit sites, including formal endpoints. Only
sites in a nonzero physical term need to meet the local maximum. -/
theorem active_acquire (s : Markers X) (r c D h : ℚ) (d : ℕ)
    (a : X → ℚ) (R : ℕ → ℚ) (hc : 0 < c) (hd : 0 < D) (hh : 0 ≤ h)
    (hn : 0 ≤ s.N r c d) (hm : 0 < s.V r d ∅)
    (ha : ∀ x, 0 ≤ a x)
    (single : ∀ x ∈ s.big, Markers.Y r c d * D ≤ s.N r c d * a x)
    (hv : ∀ x ∈ s.small, 0 ≤ s.V r d {x})
    (rounded : ∀ x ∈ s.small, h * s.V r d {x} ≤ s.V r d ∅ * a x)
    (scale : ∀ k, 1 ≤ k → k ≤ d → R k * (D*s.V r d ∅)^k ≤ s.N r c d * h^k)
    (ratio : ∀ J : Finset X, J.Nonempty → J ⊆ s.small → J.card ≤ d →
      s.V r d J ≤ R J.card * ∏ x ∈ J, s.V r d {x})
    (deg : 0 < d) (hr : 0 ≤ r) (five : s.big.card = 5) (dis : Disjoint s.big s.small)
    (v : Root X) (P : X → ℚ) (hp : ∀ x, 0 ≤ P x)
    (coeff : ∀ U, v.coeff U ≤ s.coeff c d U)
    (localMax : ∀ U, v.coeff U ≠ 0 → ∀ x ∈ U, P x ≤ r/2048)
    (income : s.N r c d / (2048*c)^d ≤ v.H)
    (out : ∀ x, a x / D ≤ v.a x) (J : Finset X) :
    acquire v.coeff P J ≤ v.H * ∏ x ∈ J, v.a x := by
  calc
    _ ≤ acquire v.coeff (fun _ => r/2048) J := acquire_mono v J hp localMax
    _ ≤ acquire (s.coeff c d) (fun _ => r/2048) J := by
      refine sum_le_sum fun U _ => ?_
      split
      · exact mul_le_mul_of_nonneg_right (coeff U) (prod_nonneg fun x _ => by positivity)
      · exact le_rfl
    _ = s.price r c d J := s.acquire_eq r c d J deg hc five dis
    _ ≤ _ := (active_price s r c D h d a R hc hd hh hn hm ha single hv rounded scale ratio J).trans
      (mul_le_mul income (prod_le_prod (fun x _ => div_nonneg (ha x) hd.le) (fun x _ => out x))
        (prod_nonneg fun x _ => div_nonneg (ha x) hd.le) v.hh)

#print axioms active_acquire
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
