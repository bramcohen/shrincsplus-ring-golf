import TreeCost2752
import Uniform2752RawPrice
import Uniform2752ShortCost

/-! Conditional prices for the actual HT1 short subtree at depth 4.
Seven independent tapes supply raw draws of range N. Reduce each draw
modulo 131, 32 or 17 according to the join that requests it. -/

namespace Uniform2752.TreeCost.HT1
open Finset BigOperators
open ShortCost (rate rate_bounds)
open JoinPrice (Fits bill)
set_option autoImplicit false

abbrev Six (N : ℕ) := ShortCost.Tape N
abbrev Five (N : ℕ) := JoinPrice.Raw.Tape N 280 × Six N × Six N
abbrev Four (N : ℕ) := JoinPrice.Raw.Tape N 688 × Five N × Five N

variable {N : ℕ}

/-- Every label below these joins has modulus one. The same x can supply
all eight short children because their calls are deterministic. -/
def sixTape (x : Tape short) (p : Six N) : Tape (atSix short) :=
  (ShortCost.labels p, x, x)

def fiveTape (x : Tape short) (p : Five N) : Tape (atFive short) :=
  (JoinPrice.Raw.labels (by decide : 1 < 32) p.1, sixTape x p.2.1, sixTape x p.2.2)

def fourTape (x : Tape short) (p : Four N) : Tape (atFour short) :=
  (JoinPrice.Raw.labels (by decide : 1 < 131) p.1, fiveTape x p.2.1, fiveTape x p.2.2)

theorem base_eq (x : Tape short) (p : Six N) (t : ℕ) :
    calls (atSix short) t (sixTape x p) = ShortCost.calls t (ShortCost.labels p) := by
  rw [short_parent]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem at_112 : ShortCost.price 112 = 147 := by decide +kernel

theorem six_fits (x : Tape short) (hN : 2^119 ≤ N) :
    Fits rate (fun t (p : Six N) => calls (atSix short) t (sixTape x p))
       140 JoinPrice.HT1.tiers := by
  intro t ht
  simp only [base_eq]
  refine (ShortCost.raw_moment hN t).trans (pow_le_pow_right₀ rate_bounds.1 ?_)
  unfold JoinPrice.HT1.tiers
  split_ifs with h
  · exact (ShortCost.price_mono h).trans_eq at_112
  · exact (ShortCost.price_mono ht).trans_eq ShortCost.price_full

def fivePrice := JoinPrice.Raw.price 32 280 (bill JoinPrice.HT1.tiers JoinPrice.HT1.tiers)

theorem five_moment (x : Tape short) (hN : 2^119 ≤ N) (t : ℕ) :
    𝔼 p : Five N, rate ^ calls (atFive short) t (fiveTape x p) ≤ rate ^ fivePrice t :=
  JoinPrice.Raw.compose (i := 1) (j := 5) (N := 280) hN (by decide) (by decide)
    rate_bounds.1 rate_bounds.2
    JoinPrice.HT1.tiers_mono JoinPrice.HT1.tiers_mono
    (six_fits x hN) (six_fits x hN) (by decide) t

def fiveTiers (t : ℕ) := if t ≤ 302 then 501 else 516

theorem five_mono : Monotone fiveTiers := by
  intro i j h
  unfold fiveTiers
  split_ifs <;> omega

set_option maxRecDepth 4096 in
theorem at_302 : fivePrice 302 = 501 := by decide +kernel

set_option maxRecDepth 4096 in
theorem at_344 : fivePrice 344 = 516 := by decide +kernel

theorem five_fits (x : Tape short) (hN : 2^119 ≤ N) :
    Fits rate (fun t (p : Five N) => calls (atFive short) t (fiveTape x p))
       344 fiveTiers := by
  have hmono : Monotone fivePrice := JoinPrice.Raw.price_mono (by decide) 280 _
  intro t ht
  refine (five_moment x hN t).trans (pow_le_pow_right₀ rate_bounds.1 ?_)
  unfold fiveTiers
  split_ifs with h
  · exact (hmono h).trans_eq at_302
  · exact (hmono ht).trans_eq at_344

def fourPrice := JoinPrice.Raw.price 131 688 (bill fiveTiers fiveTiers)

set_option maxRecDepth 4096 in
theorem at_627 : fourPrice 627 = 1598 := by decide +kernel

theorem four_moment (x : Tape short) (hN : 2^119 ≤ N) (t : ℕ) :
    𝔼 p : Four N, rate ^ calls (atFour short) t (fourTape x p) ≤ rate ^ fourPrice t :=
  JoinPrice.Raw.compose (i := 1) (j := 4) (N := 688) hN (by decide) (by decide)
    rate_bounds.1 rate_bounds.2
    five_mono five_mono (five_fits x hN) (five_fits x hN) (by decide) t

/-- Price the depth-4 subtree four right turns from the HT1 root. The
prefix demand is fixed before drawing the tapes. The child entries must
be available, but the parent scan can exhaust them without filling. -/
theorem short_subtree (x : Tape short) (hN : 2^119 ≤ N) {t : ℕ}
    (ht : t ≤ (atFour short).out) :
    𝔼 p : Four N, rate ^ calls (atFour short) t (fourTape x p) ≤ rate ^ 1598 := by
  have hmono : Monotone fourPrice := JoinPrice.Raw.price_mono (by decide) 688 _
  exact (four_moment x hN t).trans
    (pow_le_pow_right₀ rate_bounds.1 ((hmono ht).trans_eq at_627))

#print axioms base_eq
#print axioms at_112
#print axioms six_fits
#print axioms five_moment
#print axioms five_mono
#print axioms at_302
#print axioms at_344
#print axioms five_fits
#print axioms at_627
#print axioms four_moment
#print axioms short_subtree
end Uniform2752.TreeCost.HT1
