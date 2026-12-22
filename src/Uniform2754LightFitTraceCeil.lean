import Uniform2754LightStripCache
import Uniform2754LightFitStripSum

/-! UNTESTED. With the empty cache `fillStrips` is the trace sum itself, so a strip subtotal is bounded by a cap from termwise `traceSum` ceilings
and their sum, through `sumTo_le_of_ceiling`; the full receipt is not reduced. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

/-- UNTESTED. With the empty cache every entry of `fillStrips` is the trace sum. -/
theorem fillStrips_empty (q : Nat) (f : StripFamily) (b : Nat) (i : Fin 3) (k : Nat) :
    fillStrips q f (fun _ _ _ => none) b i k = traceSum q i k ((f i k).inputs k) b := rfl

/-- UNTESTED. The strip subtotal of the empty cache is at most `cap` when each `traceSum` is below its ceiling for `k <= q` and the ceilings
sum to at most `cap`. -/
theorem fillStrips_sum_le (q : Nat) (f : StripFamily) (b : Nat) (i : Fin 3) (ceiling : Nat → Nat) (cap : Nat)
    (hk : ∀ k, k ≤ q → traceSum q i k ((f i k).inputs k) b ≤ ceiling k)
    (hsum : sumTo ceiling (q+1) ≤ cap) :
    sumTo (fillStrips q f (fun _ _ _ => none) b i) (q+1) ≤ cap :=
  sumTo_le_of_ceiling _ ceiling q cap (fun k hk' => hk k hk') hsum

#print axioms fillStrips_empty
#print axioms fillStrips_sum_le
end Uniform2754.LightNumericBill
