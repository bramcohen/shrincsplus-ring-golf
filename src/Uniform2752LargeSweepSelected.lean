import Uniform2752LargeSweepSelection

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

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

#print axioms selection_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
