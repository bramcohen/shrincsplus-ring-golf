import Uniform2754LightPriceSparse
import Uniform2754LightLiveEntryCap

/-! UNTESTED. The entry ceilings of `PriceSparse` from the active product evidence, with no price certificate at absent counts: the nil case needs
nothing, the singleton case one product, and the pooled case the per-index product ceilings and their lane totals. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

/-- UNTESTED. `EntryCeil` from product evidence on the live entries only. -/
theorem entryCeil_of_active (q k x n j : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat) (K F Kc : Nat → Nat → Nat → Nat)
    (a c' g : Nat)
    (hsingle : ∀ e v, activeSplits T (n+1) = [(e, v)] → v * livePrice q k x n j p K a c' e ≤ g)
    (hF : ∀ g' d, g' < 6 → d < 4 → ∀ e, e < n+1 → T e ≠ 0 → K e g' d ≤ F e g' d)
    (hKc : ∀ g' d, g' < 6 → d < 4 → sumTo (fun e => if T e = 0 then 0 else T e * F e g' d) (n+1) ≤ Kc 0 g' d)
    (hpool : livePrice q k x n j p Kc a c' 0 ≤ g) : EntryCeil q k x n j p T K a c' g := by
  have hp := pooled_active_price_le q k x n j p T K F Kc a c' hF hKc
  unfold EntryCeil
  generalize hl : activeSplits T (n+1) = l
  rw [hl] at hp hsingle
  match l, hp, hsingle with
  | [], _, _ => trivial
  | [(e, v)], _, hs => exact hs e v rfl
  | (e1, v1) :: (e2, v2) :: rest, hp, _ => exact Nat.le_trans hp hpool

/-- UNTESTED. `splitPass` bounded from the active product evidence at each `n`, feeding `splitPass_le_of_entries`. -/
theorem splitPass_le_of_active (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes) (g : Nat → Nat) (cap : Nat)
    (F Kc : Nat → Nat → Nat → Nat → Nat)
    (hsingle : ∀ n, n < q-k-x+1 → ∀ e v, activeSplits (T n) (n+1) = [(e, v)] →
      v * livePrice q k x n (min y (q-x-(k+n))) p (K n) a (if min y (q-x-(k+n)) = 0 then 0 else c) e ≤ g n)
    (hF : ∀ n, n < q-k-x+1 → ∀ g' d, g' < 6 → d < 4 → ∀ e, e < n+1 → T n e ≠ 0 → K n e g' d ≤ F n e g' d)
    (hKc : ∀ n, n < q-k-x+1 → ∀ g' d, g' < 6 → d < 4 →
      sumTo (fun e => if T n e = 0 then 0 else T n e * F n e g' d) (n+1) ≤ Kc n 0 g' d)
    (hpool : ∀ n, n < q-k-x+1 →
      livePrice q k x n (min y (q-x-(k+n))) p (Kc n) a (if min y (q-x-(k+n)) = 0 then 0 else c) 0 ≤ g n)
    (hcap : k+x ≤ q → sumTo (fun n => D^(q-n) * R^(q-(k+n)) * g n) (q-k-x+1) ≤ cap)
    (hfirst : ¬ k+x ≤ q → D^q * R^(q-k) * g 0 ≤ cap) : splitPass D R q k x y a c p T K ≤ cap :=
  splitPass_le_of_entries D R q k x y a c p T K g cap
    (fun n hn => entryCeil_of_active q k x n _ p (T n) (K n) (F n) (Kc n) a _ (g n) (hsingle n hn) (hF n hn) (hKc n hn) (hpool n hn))
    hcap hfirst

#print axioms entryCeil_of_active
#print axioms splitPass_le_of_active
end Uniform2754.LightPriceDigits
