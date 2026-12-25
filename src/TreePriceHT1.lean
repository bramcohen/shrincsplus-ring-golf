import TreePrice2752
import Uniform2752ShortBranch

/-! Ordinary HT1 positions. The four lower rows each pass a checked
two-tier table to the next join. The input for a modulus-one subtree
is deterministic in cost and can be shared across those positions. -/

namespace Uniform2752.TreeCost.HT1
open Trees Sample
set_option autoImplicit false

variable (x : Tape short) (N : ℕ)

/-- Both the 69-entry and the 81-entry full joins use the same input
type, since they have the same two 9-entry children. -/
def bottom : Sample (full base 69) := fixed x

def seven : Sample ordinary :=
  (bottom x).pair (bottom x) N 16 81 (by decide)

def six : Sample (atSix ordinary) :=
  (seven x N).pair (seven x N) N 17 140 (by decide)

def five : Sample (atFive ordinary) :=
  (six x N).pair (six x N) N 32 344 (by decide)

def four : Sample (atFour ordinary) :=
  (five x N).pair (five x N) N 131 627 (by decide)

/-- At the final position of depth 4, use the seven independent raw
tapes and reduction of `short_subtree`. -/
def lastFour : Sample (atFour short) :=
  ⟨Four N, inferInstance, fourTape x⟩

variable {N}

theorem bottom_price : (bottom x).Upper (fun _ => 29) :=
  fixed_upper (p := full base 69) x (by decide +kernel)

set_option maxRecDepth 4096 in
theorem seven_price (hN : 2^119 ≤ N) :
    (seven x N).Upper (tiers 53 123 137) := by
  have a := bottom_price x
  have h := a.pair a hN 1 7 81 (by decide) rfl (by decide)
    monotone_const monotone_const (by decide)
  exact h.tiers (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem six_price (hN : 2^119 ≤ N) :
    (six x N).Upper (tiers 111 341 355) := by
  have a := seven_price x hN
  have h := a.pair a hN 1 6 140 (by decide) rfl (by decide)
    (tiers_mono (by decide)) (tiers_mono (by decide)) (by decide)
  exact h.tiers (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem five_price (hN : 2^119 ≤ N) :
    (five x N).Upper (tiers 298 888 906) := by
  have a := six_price x hN
  have h := a.pair a hN 1 5 344 (by decide) rfl (by decide)
    (tiers_mono (by decide)) (tiers_mono (by decide)) (by decide)
  exact h.tiers (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem four_price (hN : 2^119 ≤ N) :
    (four x N).Upper (tiers 569 2343 2375) := by
  have a := five_price x hN
  have h := a.pair a hN 1 4 627 (by decide) rfl (by decide)
    (tiers_mono (by decide)) (tiers_mono (by decide)) (by decide)
  exact h.tiers (JoinPrice.Raw.price_mono (by decide) _ _) (by decide +kernel) (by decide +kernel)

theorem lastFour_price (hN : 2^119 ≤ N) :
    (lastFour x N).Upper (fun _ => 1598) :=
  fun _ ht => short_subtree x hN ht

#print axioms bottom_price
#print axioms seven_price
#print axioms six_price
#print axioms five_price
#print axioms four_price
#print axioms lastFour_price

end Uniform2752.TreeCost.HT1
