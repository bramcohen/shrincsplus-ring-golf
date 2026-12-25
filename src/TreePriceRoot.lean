import TreePriceHT1

/-! The upper HT1 joins, ending at the actual candidate root. At each
depth only the last position has the short subtree as a descendant.
The products below keep the two child tapes independent, including
when a shape occurs at both children. -/

namespace Uniform2752.TreeCost.HT1
open Trees Sample BigOperators
set_option autoImplicit false

variable (x : Tape short) (N : ℕ)

def three := (four x N).pair (four x N) N 256 1185 (by decide)
def lastThree := (four x N).pair (lastFour x N) N 256 1185 (by decide)

def two := (three x N).pair (three x N) N 512 2283 (by decide)
def lastTwo := (three x N).pair (lastThree x N) N 512 2283 (by decide)

def one := (two x N).pair (two x N) N 512 9270 (by decide)
def lastOne := (two x N).pair (lastTwo x N) N 512 9270 (by decide)

/-- One independent raw tape per charged join, with the deterministic
modulus-one lists supplied by x. The root type checks the whole shape. -/
def experiment : Sample ht1 :=
  (one x N).pair (lastOne x N) N 78 1090041 (by decide)

variable {N}

set_option maxRecDepth 4096 in
theorem three_price (hN : 2^119 ≤ N) :
    (three x N).Upper (tiers 1105 5782 5827) := by
  have a := four_price x hN
  have h := a.pair a hN 1 3 1185 (by decide) rfl (by decide)
    (tiers_mono (by decide)) (tiers_mono (by decide)) (by decide)
  exact h.tiers (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem lastThree_price (hN : 2^119 ≤ N) :
    (lastThree x N).Upper (tiers 1105 5036 5077) := by
  have h := (four_price x hN).pair (lastFour_price x hN) hN 1 3 1185
    (by decide) rfl (by decide) (tiers_mono (by decide)) monotone_const (by decide)
  exact h.tiers (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem two_price (hN : 2^119 ≤ N) :
    (two x N).Upper (tiers 2150 13718 13795) := by
  have a := three_price x hN
  have h := a.pair a hN 1 2 2283 (by decide) rfl (by decide)
    (tiers_mono (by decide)) (tiers_mono (by decide)) (by decide)
  exact h.tiers (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem lastTwo_price (hN : 2^119 ≤ N) :
    (lastTwo x N).Upper (tiers 2150 12972 13048) := by
  have h := (three_price x hN).pair (lastThree_price x hN) hN 1 2 2283
    (by decide) rfl (by decide) (tiers_mono (by decide)) (tiers_mono (by decide)) (by decide)
  exact h.tiers (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
theorem one_price (hN : 2^119 ≤ N) :
    (one x N).Upper (fun _ => 32054) := by
  have a := two_price x hN
  have h := a.pair a hN 1 1 9270 (by decide) rfl (by decide)
    (tiers_mono (by decide)) (tiers_mono (by decide)) (by decide)
  exact h.cap (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel)

set_option maxRecDepth 12000 in
theorem lastOne_price (hN : 2^119 ≤ N) :
    (lastOne x N).Upper (fun _ => 31307) := by
  have h := (two_price x hN).pair (lastTwo_price x hN) hN 1 1 9270
    (by decide) rfl (by decide) (tiers_mono (by decide)) (tiers_mono (by decide)) (by decide)
  exact h.cap (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel)

/-- The two depth-1 prices plus all 18,540 possible root reads. This
holds for a fixed demand under the product sample, even on exhaustion. -/
theorem tree_moment (hN : 2^119 ≤ N) {t : ℕ}
    (ht : t ≤ (JoinTails.widths 1).get 0) :
    (experiment x N).moment t ≤ ShortCost.rate ^ 81901 :=
  (one_price x hN).capped (lastOne_price x hN) hN 1090041 (by decide : 1 < 78)
    rfl t ht

/-- This also covers a stopped prefix selected using the labels already
seen. It charges at most one traversal of this sampled tree. -/
theorem adaptive_tree_moment (hN : 2^119 ≤ N) (demand : (experiment x N).Ω → ℕ)
    (ht : ∀ ω, demand ω ≤ (JoinTails.widths 1).get 0) :
    let _ := (experiment x N).finite
    𝔼 ω, ShortCost.rate ^ calls ht1 (demand ω) ((experiment x N).tape ω) ≤
      ShortCost.rate ^ 81901 := by
  have h : (experiment x N).Upper (fun _ => 81901) := fun _ h => tree_moment x hN h
  exact h.adaptive demand ht

#print axioms three_price
#print axioms lastThree_price
#print axioms two_price
#print axioms lastTwo_price
#print axioms one_price
#print axioms lastOne_price
#print axioms tree_moment
#print axioms adaptive_tree_moment

end Uniform2752.TreeCost.HT1
