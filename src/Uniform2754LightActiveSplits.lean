import Uniform2754LightLivePrice
import Uniform2754LightWeightedLanes
import Uniform2754LightCountBill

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

private theorem singletonPrice (q k x n y : Nat) (p : Nat → Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c e v : Nat) :
    v * livePrice q k x n y p K a c e =
      livePrice q k x n y p (fun _ g d => v * K e g d) a c 0 := by
  have pull (f g : Nat → Nat) (m : Nat) (h : ∀ j, v * f j = g j) :
      v * sumTo f m = sumTo g m := by
    induction m with
    | zero => simp [sumTo]
    | succ m ih => rw [sumTo, sumTo g, Nat.mul_add, ih, h]
  have skip (r s : Nat) : (if s = 0 then 0 else r*s) = r*s := by
    by_cases z : s = 0 <;> simp [z]
  simp only [livePrice_eq, price, skip]
  rw [← Nat.mul_assoc v]
  apply congrArg (fun z => z * (2^24) ^ (q-k-x-n-y))
  apply pull
  intro g
  rw [← Nat.mul_assoc v]
  apply congrArg (fun z => z * (p g 2 ^ x * p g 3 ^ y))
  apply pull
  intro d
  exact Nat.mul_left_comm _ _ _

private def priceEntries (q k x n y : Nat) (p : Nat → Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c : Nat) (entries : List (Nat × Nat)) :=
  match entries with
  | [] => 0
  | [(e,v)] => v * livePrice q k x n y p K a c e
  | _ => livePrice q k x n y p (fun _ g d => splitDot (fun e => K e g d) entries) a c 0

private theorem priceEntries_eq (q k x n y : Nat) (p : Nat → Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c : Nat) (entries : List (Nat × Nat)) :
    priceEntries q k x n y p K a c entries =
      livePrice q k x n y p (fun _ g d => splitDot (fun e => K e g d) entries) a c 0 := by
  cases entries with
  | nil => simp [priceEntries, livePrice, splitDot, liveGroup, sumTo, Nat.shiftLeft_eq]
  | cons pair rest =>
    cases pair with
    | mk e v =>
      cases rest with
      | nil =>
        simp only [priceEntries, splitDot, Nat.zero_add]
        exact singletonPrice q k x n y p K a c e v
      | cons _ _ => rfl

def splitPrice (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c : Nat) :=
  priceEntries q k x n y p K a c (activeSplits T (n+1))

theorem splitPrice_eq (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c : Nat) :
    splitPrice q k x n y p T K a c = weightedPrice q k x n y p T K a c := by
  simp only [splitPrice, priceEntries_eq, livePrice_eq, splitDot_eq, weightedPrice, weighted]

#print axioms splitPrice_eq
end Uniform2754.LightPriceDigits
