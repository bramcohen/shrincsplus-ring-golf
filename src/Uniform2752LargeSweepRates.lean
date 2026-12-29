import Uniform2752LargeSweepPermutation
import Uniform2752LargeSweepSelected

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [DecidableEq X]

/-- Distinct short sites can carry equal weights. The designated list is a
list of sites with multiplicity of weights preserved. -/
structure Markers (X : Type) [DecidableEq X] where
  big : Finset X
  small : Finset X
  weight : X → ℚ
  full : ∀ x, x ∉ big → x ∈ small

def Markers.V (s : Markers X) (r : ℚ) (d : ℕ) (J : Finset X) :=
  chosen r (ordinary r (((s.small \ J).toList).map s.weight) 0)
    (J.toList.map s.weight) d

theorem oversized (s : Markers X) (r : ℚ) (d : ℕ) (J : Finset X) (large : d < J.card) :
    s.V r d J = 0 :=
  chosen_zero _ _ _ _ (by simpa using large)

def Markers.Y (r c : ℚ) (d : ℕ) := r * 2048^(d-1) * c^d

def Markers.N (s : Markers X) (r c : ℚ) (d : ℕ) := 5 * Markers.Y r c d + s.V r d ∅

def Markers.price (s : Markers X) (r c : ℚ) (d : ℕ) (J : Finset X) :=
  selected s.big (s.N r c d) (Markers.Y r c d) (s.V r d) J / (2048*c)^d

/-- Only the ratio table and the rounded integer inequalities are needed
for an active short-marker polynomial. -/
theorem active_price (s : Markers X) (r c D h : ℚ) (d : ℕ)
    (a : X → ℚ) (R : ℕ → ℚ) (hc : 0 < c) (hd : 0 < D) (hh : 0 ≤ h)
    (hn : 0 ≤ s.N r c d) (hm : 0 < s.V r d ∅)
    (ha : ∀ x, 0 ≤ a x)
    (single : ∀ x ∈ s.big, Markers.Y r c d * D ≤ s.N r c d * a x)
    (hv : ∀ x ∈ s.small, 0 ≤ s.V r d {x})
    (rounded : ∀ x ∈ s.small, h * s.V r d {x} ≤ s.V r d ∅ * a x)
    (scale : ∀ k, 1 ≤ k → k ≤ d → R k * (D*s.V r d ∅)^k ≤ s.N r c d * h^k)
    (ratio : ∀ J : Finset X, J.Nonempty → J ⊆ s.small → J.card ≤ d →
      s.V r d J ≤ R J.card * ∏ x ∈ J, s.V r d {x})
    (J : Finset X) :
    s.price r c d J ≤ s.N r c d / (2048*c)^d * ∏ x ∈ J, (a x / D) := by
  unfold Markers.price
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (mul_nonneg (by decide) hc.le) _)
  refine selection_all s.big _ _ D h (s.V r d ∅) d a (fun x => s.V r d {x}) (s.V r d) R
    hn hd hh hm ha single (fun x hx => hv x (s.full x hx))
    (fun x hx => rounded x (s.full x hx)) scale ?_ (fun T _ => oversized s r d T) J
  exact fun T ne dis => ratio T ne (fun x hx => s.full x (disjoint_left.mp dis hx))

#print axioms active_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
