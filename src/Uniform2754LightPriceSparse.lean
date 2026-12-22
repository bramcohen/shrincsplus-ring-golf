import Uniform2754LightPassBill
import Uniform2754LightPriceActive

/-! UNTESTED. Active-entry bounds connected to the `splitPass` ceiling: at each `n` in the exact range `n < q-k-x+1` and the selected lane
`j = min y (q-x-(k+n))` with flag `if j = 0 then 0 else c`, the `splitPrice` ceiling is the one of the entries returned by `activeSplits`. A zero count
has an empty entry list, so its ceiling is zero and no unused data are enumerated. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

/-- UNTESTED. Entry level ceiling at one `n`: the single entry and pooled cases ask for their own ceiling, the empty case none. -/
def EntryCeil (q k x n j : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat) (K : Nat → Nat → Nat → Nat) (a c' g : Nat) : Prop :=
  match activeSplits T (n+1) with
  | [] => True
  | [(e,v)] => v * livePrice q k x n j p K a c' e ≤ g
  | l => livePrice q k x n j p (fun _ g' d => splitDot (fun e => K e g' d) l) a c' 0 ≤ g

/-- UNTESTED. The entry level ceiling bounds `splitPrice`. -/
theorem splitPrice_le_of_entryCeil (q k x n j : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c' g : Nat) (h : EntryCeil q k x n j p T K a c' g) :
    splitPrice q k x n j p T K a c' ≤ g := by
  rw [splitPrice_view]
  unfold EntryCeil at h
  unfold priceEntriesView
  generalize activeSplits T (n+1) = l at h ⊢
  match l, h with
  | [], _ => exact Nat.zero_le _
  | [(e,v)], h => exact h
  | (e1,v1) :: (e2,v2) :: rest, h => exact h

/-- UNTESTED. `splitPass` bounded from entry level ceilings at each `n` of the exact range and the selected lane. -/
theorem splitPass_le_of_entries (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes) (g : Nat → Nat) (cap : Nat)
    (h : ∀ n, n < q-k-x+1 →
      EntryCeil q k x n (min y (q-x-(k+n))) p (T n) (K n) a (if min y (q-x-(k+n)) = 0 then 0 else c) (g n))
    (hcap : k+x ≤ q → sumTo (fun n => D^(q-n) * R^(q-(k+n)) * g n) (q-k-x+1) ≤ cap)
    (hfirst : ¬ k+x ≤ q → D^q * R^(q-k) * g 0 ≤ cap) : splitPass D R q k x y a c p T K ≤ cap :=
  splitPass_le_cap D R q k x y a c p T K g cap
    (fun n hn => splitPrice_le_of_entryCeil _ _ _ _ _ _ _ _ _ _ _ (h n hn)) hcap hfirst

#print axioms splitPrice_le_of_entryCeil
#print axioms splitPass_le_of_entries
end Uniform2754.LightPriceDigits
