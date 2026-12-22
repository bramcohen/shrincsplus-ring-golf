import Uniform2754LightPriceSparse
import Uniform2754LightBarePassCap

/-! UNTESTED. `barePrefix` through the sparse pass ceiling on the true retained indices; the nonfinal wild suffix obligation is discharged from these sparse bounds. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

/-- UNTESTED. `barePrefix <= cap` from sparse entry ceilings `g y a c n` at the exact `n` range and selected lane of each active `y, a, c`, whose weighted totals
are below `ceil y a c`, and a cap on the retained total. -/
theorem barePrefix_le_active (D R q k x : Nat) (Tc : Counts) (p : Nat → Nat → Nat) (K : Lanes)
    (g : Nat → Nat → Nat → Nat → Nat) (ceil : Nat → Nat → Nat → Nat) (cap : Nat)
    (h : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      ∀ n, n < q-k-x+1 →
        EntryCeil q k x n (min y (q-x-(k+n))) p (bareDigit q k x Tc y c n) (K n) a (if min y (q-x-(k+n)) = 0 then 0 else c) (g y a c n))
    (hsum : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      (k+x ≤ q → sumTo (fun n => D^(q-n) * R^(q-(k+n)) * g y a c n) (q-k-x+1) ≤ ceil y a c) ∧
      (¬ k+x ≤ q → D^q * R^(q-k) * g y a c 0 ≤ ceil y a c))
    (hcap : retainedSum q k x ceil ≤ cap) : barePrefix D R q k x Tc p K ≤ cap :=
  barePrefix_le_cap D R q k x Tc p K ceil cap
    (fun y hy a ha c hc =>
      splitPass_le_of_entries D R q k x y a c p _ K (g y a c) (ceil y a c) (h y hy a ha c hc)
        (fun hk => (hsum y hy a ha c hc).1 hk) (fun hk => (hsum y hy a ha c hc).2 hk)) hcap

#print axioms barePrefix_le_active
end Uniform2754.LightPriceDigits
