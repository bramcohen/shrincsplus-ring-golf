import Uniform2754LightActiveSplits

/-! UNTESTED. A `splitPrice` bound from ceilings on the entries returned by `activeSplits`, with no hypothesis for discarded entries. The private
`priceEntries` recursion is reproduced as a public view whose equality with `splitPrice` is `rfl`; its three cases are the empty list, one entry and
several entries. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

/-- UNTESTED. Public copy of the private `priceEntries`. -/
def priceEntriesView (q k x n y : Nat) (p : Nat → Nat → Nat) (K : Nat → Nat → Nat → Nat) (a c : Nat)
    (entries : List (Nat × Nat)) :=
  match entries with
  | [] => 0
  | [(e,v)] => v * livePrice q k x n y p K a c e
  | _ => livePrice q k x n y p (fun _ g d => splitDot (fun e => K e g d) entries) a c 0

/-- UNTESTED. `splitPrice` is the view over the active entries, by `rfl`. -/
theorem splitPrice_view (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c : Nat) :
    splitPrice q k x n y p T K a c = priceEntriesView q k x n y p K a c (activeSplits T (n+1)) := rfl

/-- UNTESTED. The one entry case: a ceiling on the entry term alone. -/
theorem splitPrice_le_single (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c e v cap : Nat) (hact : activeSplits T (n+1) = [(e,v)])
    (h : v * livePrice q k x n y p K a c e ≤ cap) : splitPrice q k x n y p T K a c ≤ cap := by
  rw [splitPrice_view, hact]
  exact h

/-- UNTESTED. The empty case needs no ceiling. -/
theorem splitPrice_le_nil (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c cap : Nat) (hact : activeSplits T (n+1) = []) :
    splitPrice q k x n y p T K a c ≤ cap := by
  rw [splitPrice_view, hact]
  exact Nat.zero_le _

/-- UNTESTED. The several entries case: a ceiling on the pooled price over the returned entries only. -/
theorem splitPrice_le_pooled (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c cap e1 v1 e2 v2 : Nat) (rest : List (Nat × Nat))
    (hact : activeSplits T (n+1) = (e1,v1) :: (e2,v2) :: rest)
    (h : livePrice q k x n y p (fun _ g d => splitDot (fun e => K e g d) ((e1,v1) :: (e2,v2) :: rest)) a c 0 ≤ cap) :
    splitPrice q k x n y p T K a c ≤ cap := by
  rw [splitPrice_view, hact]
  exact h

#print axioms splitPrice_view
#print axioms splitPrice_le_single
#print axioms splitPrice_le_nil
#print axioms splitPrice_le_pooled
end Uniform2754.LightPriceDigits
