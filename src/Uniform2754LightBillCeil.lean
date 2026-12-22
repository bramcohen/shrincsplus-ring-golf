import Uniform2754LightBillFold
import Uniform2754LightFitStripSum

/-! UNTESTED. Bills compared against per-`n` ceilings on `0..q-k-x`, with the nonnegative factors `D^(q-n) * R^(q-(k+n))` unchanged and the size
condition `k + x <= q` preserved. -/
namespace Uniform2754.LightBillFold
open Uniform2754.LightCost

/-- UNTESTED. A bill is bounded by the same weighted sum of per-`n` ceilings. -/
theorem bill_le_of_ceil (D R q k x : Nat) (f g : Nat → Nat) (size : k+x ≤ q)
    (h : ∀ n, n < q-k-x+1 → f n ≤ g n) :
    bill D R q k x f ≤ sumTo (fun n => D^(q-n) * R^(q-(k+n)) * g n) (q-k-x+1) := by
  rw [bill_eq D R q k x f size]
  apply sumTo_le_sumTo
  intro n hn
  exact Nat.mul_le_mul_left _ (h n hn)

/-- UNTESTED. The same with a cap on the weighted ceiling total. -/
theorem bill_le_cap (D R q k x : Nat) (f g : Nat → Nat) (cap : Nat) (size : k+x ≤ q)
    (h : ∀ n, n < q-k-x+1 → f n ≤ g n)
    (hcap : sumTo (fun n => D^(q-n) * R^(q-(k+n)) * g n) (q-k-x+1) ≤ cap) : bill D R q k x f ≤ cap :=
  Nat.le_trans (bill_le_of_ceil D R q k x f g size h) hcap

#print axioms bill_le_of_ceil
#print axioms bill_le_cap
end Uniform2754.LightBillFold
