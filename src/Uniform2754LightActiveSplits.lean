import Uniform2754LightLiveTile

/-! UNTESTED. Retain the split index and weight together so every group
can use the same list without rereading the arrival table. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

def activeSplits (T : Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | j+1 =>
    let v := T j
    if v = 0 then activeSplits T j else (j,v) :: activeSplits T j

def splitDot (f : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j,v) :: rest => splitDot f rest + v * f j

theorem splitDot_eq (T f : Nat → Nat) (m : Nat) :
    splitDot f (activeSplits T m) =
      sumTo (fun e => if T e = 0 then 0 else T e * f e) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : T m = 0 <;> simp [activeSplits, h, splitDot, sumTo, ih]

def splitPrice (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c : Nat) :=
  let entries := activeSplits T (n+1)
  livePrice q k x n y p (fun _ g d => splitDot (fun e => K e g d) entries) a c 0

theorem splitPrice_eq (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c : Nat) :
    splitPrice q k x n y p T K a c = weightedPrice q k x n y p T K a c := by
  simp only [splitPrice, livePrice_eq, splitDot_eq, weightedPrice, weighted]

#print axioms splitPrice_eq
end Uniform2754.LightPriceDigits
