import Uniform2754LightSplitPrefix

/-! UNTESTED. A common multiplicity on all arrivals can be applied
after summing the kernel products, even when that multiplicity is zero. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

theorem sumScale (r : Nat) (f g : Nat → Nat) (m : Nat)
    (eq : ∀ j, f j = r * g j) : sumTo f m = r * sumTo g m := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih => rw [sumTo, sumTo g, ih, eq m, Nat.mul_add]

private theorem skipLeft (a b : Nat) : (if a = 0 then 0 else a*b) = a*b := by
  by_cases h : a = 0 <;> simp [h]

private theorem skipRight (a b : Nat) : (if b = 0 then 0 else a*b) = a*b := by
  by_cases h : b = 0 <;> simp [h]

theorem splitPrice_scale (r q k x n y : Nat) (p : Nat → Nat → Nat)
    (T U : Nat → Nat) (K : Nat → Nat → Nat → Nat) (a c : Nat)
    (eq : ∀ e, T e = r * U e) :
    splitPrice q k x n y p T K a c = r * splitPrice q k x n y p U K a c := by
  have lane (g d : Nat) : weighted n T K g d = r * weighted n U K g d := by
    unfold weighted
    apply sumScale
    intro e
    rw [skipLeft, skipLeft, eq e, Nat.mul_assoc]
  simp only [splitPrice_eq, weightedPrice, price, skipRight]
  rw [← Nat.mul_assoc r]
  apply congrArg (fun z => z * (2^24) ^ (q-k-x-n-y))
  apply sumScale
  intro g
  rw [← Nat.mul_assoc r]
  apply congrArg (fun z => z * (p g 2 ^ x * p g 3 ^ y))
  apply sumScale
  intro d
  rw [lane]
  ac_rfl

#print axioms splitPrice_scale
end Uniform2754.LightPriceDigits
