import Uniform2754LightSplitDotCap
import Uniform2754LightPriceActive

/-! UNTESTED. Pooled lane bounds for `priceEntriesView` from the sparse product ceilings: `livePrice` is monotone in its lane values, and the pooled lane
function is `splitDot` over the entries, bounded by `splitDot_active_cap`. The menu choice stays separate in `p`. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

/-- UNTESTED. `livePrice` is monotone in its lane function. -/
theorem livePrice_le_of_lanes (q k x n y : Nat) (p : Nat → Nat → Nat) (K K' : Nat → Nat → Nat → Nat) (a c e e' : Nat)
    (h : ∀ g d, g < 6 → d < 4 → K e g d ≤ K' e' g d) :
    livePrice q k x n y p K a c e ≤ livePrice q k x n y p K' a c e' := by
  unfold livePrice
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  apply Nat.mul_le_mul_right
  apply sumTo_le_sumTo
  intro g hg
  rw [liveGroup_eq, liveGroup_eq]
  apply Nat.mul_le_mul_right
  apply sumTo_le_sumTo
  intro d hd
  dsimp only
  by_cases h1 : K e g d = 0
  · simp [h1]
  · by_cases h2 : K' e' g d = 0
    · exact absurd (Nat.le_zero.1 (h2 ▸ h g d hg hd)) h1
    · rw [if_neg h1, if_neg h2]
      exact Nat.mul_le_mul_left _ (h g d hg hd)

/-- UNTESTED. The pooled `priceEntriesView` price for several entries is bounded by `livePrice` with the lane ceiling `Kc` once the pooled lane function
is below `Kc` at every group and digit. -/
theorem pooled_price_le (q k x n y : Nat) (p : Nat → Nat → Nat) (K Kc : Nat → Nat → Nat → Nat) (a c : Nat)
    (entries : List (Nat × Nat)) (h : ∀ g d, g < 6 → d < 4 → splitDot (fun e => K e g d) entries ≤ Kc 0 g d) :
    livePrice q k x n y p (fun _ g d => splitDot (fun e => K e g d) entries) a c 0 ≤ livePrice q k x n y p Kc a c 0 :=
  livePrice_le_of_lanes q k x n y p _ Kc a c 0 0 h

/-- UNTESTED. For the active entries the pooled lane function is below `Kc` from per-index product ceilings, asked only at indices below `n+1` with a
nonzero count. -/
theorem pooled_active_price_le (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat) (K F : Nat → Nat → Nat → Nat)
    (Kc : Nat → Nat → Nat → Nat) (a c : Nat)
    (hF : ∀ g d, g < 6 → d < 4 → ∀ e, e < n+1 → T e ≠ 0 → K e g d ≤ F e g d)
    (hKc : ∀ g d, g < 6 → d < 4 → sumTo (fun e => if T e = 0 then 0 else T e * F e g d) (n+1) ≤ Kc 0 g d) :
    livePrice q k x n y p (fun _ g d => splitDot (fun e => K e g d) (activeSplits T (n+1))) a c 0 ≤
      livePrice q k x n y p Kc a c 0 :=
  pooled_price_le q k x n y p K Kc a c _ (fun g d hg hd =>
    splitDot_active_cap T (fun e => K e g d) (fun e => F e g d) (n+1) _ (fun e he hz => hF g d hg hd e he hz) (hKc g d hg hd))

#print axioms livePrice_le_of_lanes
#print axioms pooled_active_price_le
end Uniform2754.LightPriceDigits
