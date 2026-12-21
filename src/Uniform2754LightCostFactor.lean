import Uniform2754LightMask
import Mathlib.Tactic.Ring
/-!
UNTESTED (not built by the author).

Factorization of the step cost `costN` for a product-form continuation.  The continuation of the step is
`F hb s hit = c hb s hit * P^s * Q^(k+n-s) * Z`: the destination value `C * A^s * B^(k+n-s) * X^x * Y^r` of the
product-form supersolution splits into a part `c` that depends only on the outgoing bit, the age class and the tag,
the slopes `P^s * Q^(k+n-s)` of the new ones and twos, and the factor `Z` that does not depend on the sum variables.
Then `Z` and the arrival multiplier `D^(q-n) * R^(q-(k+n))` come out of the sum, and what is left is the sum over the
age `s` of `P^s * Q^(k+n-s)` times the table sum `∑ hb, t, billN * c` (`costN_factor`).  Dividing by the table value of
the source gives the per-class ratios that must be at most one.

* `costN_factor`: the identity;
* `costN_factor_le`: if the class sum is at most `ρ * Zs` the step cost is at most `D^(q-n) R^(q-(k+n)) Z * ρ * Zs`.

No `sorry`.
-/
namespace Uniform2754.LightCost
open Finset

/-- The age sum of the factored step: `P^s * Q^(k+n-s)` times the bill-weighted class sum. -/
def ageSum (q k n : Nat) (M : Nat → Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat)
    (c : Nat → Nat → Nat → Nat) (P Q : Nat) : Nat :=
  sumTo (fun s => P ^ s * Q ^ (k + n - s) *
    sumTo (fun hb => sumTo (fun t => billN q n M W s hb t * c hb s (if s = k + n then 0 else t)) 4) 2)
    (k + n + 1)

theorem costN_factor (D R q k x n : Nat) (M : Nat → Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat)
    (c : Nat → Nat → Nat → Nat) (P Q Z : Nat) :
    costN D R q k x n M W (fun hb s hit => c hb s hit * P ^ s * Q ^ (k + n - s) * Z) =
      if k + x + n ≤ q then D ^ (q - n) * R ^ (q - (k + n)) * Z * ageSum q k n M W c P Q else 0 := by
  unfold costN ageSum
  by_cases h : k + x + n ≤ q
  · rw [if_pos h, if_pos h]
    simp only [sumTo_eq_range]
    have key : ∀ s : Nat, ∑ hb ∈ range 2, ∑ t ∈ range 4,
        billN q n M W s hb t * (c hb s (if s = k + n then 0 else t) * P ^ s * Q ^ (k + n - s) * Z) =
        Z * (P ^ s * Q ^ (k + n - s) * ∑ hb ∈ range 2, ∑ t ∈ range 4,
          billN q n M W s hb t * c hb s (if s = k + n then 0 else t)) := by
      intro s
      simp only [mul_sum]
      refine sum_congr rfl fun hb _ => sum_congr rfl fun t _ => ?_
      ring
    rw [sum_congr rfl fun s _ => key s, ← mul_sum]
    ring
  · rw [if_neg h, if_neg h]

theorem costN_factor_le (D R q k x n : Nat) (M : Nat → Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat)
    (c : Nat → Nat → Nat → Nat) (P Q Z ρ Zs : Nat)
    (h : ageSum q k n M W c P Q ≤ ρ * Zs) :
    costN D R q k x n M W (fun hb s hit => c hb s hit * P ^ s * Q ^ (k + n - s) * Z) ≤
      D ^ (q - n) * R ^ (q - (k + n)) * Z * (ρ * Zs) := by
  rw [costN_factor]
  split_ifs
  · exact Nat.mul_le_mul_left _ h
  · exact Nat.zero_le _

#print axioms costN_factor
#print axioms costN_factor_le
end Uniform2754.LightCost
