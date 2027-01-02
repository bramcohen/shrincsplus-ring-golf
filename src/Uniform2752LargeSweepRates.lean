import Uniform2752LargeSweepTails
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Uniform2752LargeSweepPermutation

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section


section
variable {X : Type}

/-- Selection by a common multiplier and individual upward rounding.
Here r is the ratio bound for sets with the cardinality of J and m is
the unselected moment. All powers are taken before rounding. -/
theorem selection (J : Finset X) (v a : X → ℚ) (cost N r h m D : ℚ)
    (hv : ∀ x ∈ J, 0 ≤ v x) (ha : ∀ x ∈ J, h * v x ≤ m * a x)
    (hn : 0 ≤ N) (hh : 0 ≤ h) (hm : 0 < m) (hd : 0 < D)
    (ratio : cost ≤ r * ∏ x ∈ J, v x)
    (scale : r * (D * m)^J.card ≤ N * h^J.card) :
    cost ≤ N * ∏ x ∈ J, (a x / D) := by
  have mul : h^J.card * ∏ x ∈ J, v x ≤ m^J.card * ∏ x ∈ J, a x := by
    simpa only [prod_mul_distrib,prod_const] using
      prod_le_prod (s := J) (f := fun x => h * v x) (g := fun x => m * a x)
        (fun x hx => mul_nonneg hh (hv x hx)) ha
  rw [prod_div_distrib,prod_const,← mul_div_assoc,le_div_iff₀ (pow_pos hd _)]
  apply le_of_mul_le_mul_right _ (pow_pos hm J.card)
  calc
    _ ≤ (r * ∏ x ∈ J, v x) * D^J.card * m^J.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio
        (pow_pos hd _).le) (pow_pos hm _).le
    _ = r * (D * m)^J.card * ∏ x ∈ J, v x := by rw [mul_pow]; ring
    _ ≤ N * h^J.card * ∏ x ∈ J, v x :=
      mul_le_mul_of_nonneg_right scale (prod_nonneg hv)
    _ = N * (h^J.card * ∏ x ∈ J, v x) := mul_assoc _ _ _
    _ ≤ N * (m^J.card * ∏ x ∈ J, a x) := mul_le_mul_of_nonneg_left mul hn
    _ = _ := by ring
end

section
variable {X : Type} [DecidableEq X]

/-- Selection cost before dividing by the common denominator.
The singleton alternatives are disjoint from the short-marker power. -/
def selected (big : Finset X) (N Y : ℚ) (V : Finset X → ℚ) (J : Finset X) : ℚ :=
  if J = ∅ then N else if Disjoint J big then V J else if J.card = 1 then Y else 0

theorem selection_all (big : Finset X) (N Y D h m : ℚ) (d : ℕ)
    (a v : X → ℚ) (V : Finset X → ℚ) (R : ℕ → ℚ)
    (hn : 0 ≤ N) (hd : 0 < D) (hh : 0 ≤ h) (hm : 0 < m)
    (ha : ∀ x, 0 ≤ a x)
    (single : ∀ x ∈ big, Y * D ≤ N * a x)
    (hv : ∀ x ∉ big, 0 ≤ v x)
    (rounded : ∀ x ∉ big, h * v x ≤ m * a x)
    (scale : ∀ k, 1 ≤ k → k ≤ d → R k * (D*m)^k ≤ N * h^k)
    (ratio : ∀ J : Finset X, J.Nonempty → Disjoint J big → J.card ≤ d →
      V J ≤ R J.card * ∏ x ∈ J, v x)
    (zero : ∀ J : Finset X, Disjoint J big → d < J.card → V J = 0)
    (J : Finset X) : selected big N Y V J ≤ N * ∏ x ∈ J, (a x / D) := by
  have pos : 0 ≤ N * ∏ x ∈ J, (a x / D) :=
    mul_nonneg hn (prod_nonneg fun x _ => div_nonneg (ha x) hd.le)
  unfold selected
  split
  · subst J
    simp
  · rename_i ne
    have nonempty := nonempty_iff_ne_empty.mpr ne
    split
    · rename_i dis
      by_cases size : J.card ≤ d
      · exact selection J v a (V J) N (R J.card) h m D
          (fun x hx => hv x (disjoint_left.mp dis hx))
          (fun x hx => rounded x (disjoint_left.mp dis hx))
          hn hh hm hd (ratio J nonempty dis size) (scale _ (card_pos.mpr nonempty) size)
      · rw [zero J dis (by omega)]
        exact pos
    · rename_i overlap
      split
      · rename_i one
        obtain ⟨x,rfl⟩ := card_eq_one.mp one
        have mem : x ∈ big := by simpa using overlap
        rw [prod_singleton,← mul_div_assoc,le_div_iff₀ hd]
        exact single x mem
      · exact pos
end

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

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
