import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Star
import Mathlib.Data.Rat.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The zero row carries the residual charge. Rows two through n pay for
the secondary trail of that cardinality. Prices are integers in units
of 2^-160 for primary terms, 2^-2048 for secondary terms and 2^-256
for the final vector. -/
namespace Uniform2754.ShortBill
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2300

abbrev Matrix := List (List ℕ)

def term (m : Matrix) (s d : ℕ) : ℕ :=
  if s ≤ d then (m.getD s []).getD (d-s) 0 else 0

def total (m : Matrix) (a : List ℕ) (n d : ℕ) :=
  (∑ s ∈ Icc 2 n, term m s d * a.getD s 0) + term m 0 d * a.getD 0 0

def fits (m : Matrix) (a xs : List ℕ) (n : ℕ) :=
  (List.range (n+1)).all fun d => decide (total m a n d ≤ xs.getD d 0 * 2^1952)

def primary (m : Matrix) (s d : ℕ) := (term m s d : ℚ) / 2^160
def amount (a : List ℕ) (s : ℕ) := (a.getD s 0 : ℚ) / 2^2048

theorem paid {m : Matrix} {a xs : List ℕ} {n d : ℕ}
    (ok : fits m a xs n = true) (hd : d ≤ n)
    {F u : ℚ} {D : ℕ → ℚ}
    (hF : F ≤ primary m 0 d) (hu : 0 ≤ u) (cu : u ≤ amount a 0)
    (bound : ∀ s ∈ Icc 2 n, D s ≤ amount a s) :
    (∑ s ∈ Icc 2 n, primary m s d * D s) + F*u ≤ (xs.getD d 0 : ℚ) / 2^256 := by
  have h := of_decide_eq_true (List.all_eq_true.mp ok d
    (List.mem_range.mpr (Nat.lt_succ_of_le hd)))
  have nn (s : ℕ) : 0 ≤ primary m s d := by unfold primary; positivity
  refine le_trans (add_le_add (sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (bound s hs) (nn s)) (mul_le_mul hF cu hu (nn 0))) ?_
  have part (s : ℕ) : primary m s d * amount a s =
      ((term m s d * a.getD s 0 : ℕ) : ℚ) / 2^2208 := by
    rw [primary,amount,div_mul_div_comm,Nat.cast_mul,← pow_add]
  simp only [part,← sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  change (total m a n d : ℚ) / 2^2208 ≤ _
  rw [show (2208:ℕ) = 1952+256 by decide,pow_add,← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h

#print axioms paid
end Uniform2754.ShortBill
