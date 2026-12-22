import Uniform2754LightSixSplit

/-! UNTESTED. The shared wild multiplicity. `feeSum q fee k` is the nested sum of the fee over `x, y, z, a, b, t` for a fixed `k`
(the same ranges as `sixAmount`); `sixAmount_wild` shows the wild-only amount `sixAmount q 0 wild fee` is
`sumTo (fun k => wild k * feeSum q fee k) (q+1)`. The fee sum does not depend on `wild`, so the same `feeSum` serves every
stage and only the one multiplication per `k` changes. No `sorry`. -/
namespace Uniform2754.LightSixAmount
open Uniform2754.LightCost

theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) : sumTo (fun i => c * f i) n = c * sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih, Nat.mul_add]

def feeSum (q : Nat) (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (k : Nat) : Nat :=
  sumTo (fun x => sumTo (fun y => sumTo (fun z =>
    sumTo (fun a => sumTo (fun b => sumTo (fun t => fee k x y z a b t) (if z == 0 then 1 else 2))
      (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)) (q+1-k-x-y)) (q+1-k-x)) (q+1-k)

theorem sixAmount_wild (q : Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
    sixAmount q (fun _ _ _ _ _ _ _ => 0) wild fee = sumTo (fun k => wild k * feeSum q fee k) (q+1) := by
  simp only [sixAmount, feeSum, sixTerm_eq, Nat.zero_add, sumTo_mul_left]

#print axioms sumTo_mul_left
#print axioms sixAmount_wild
end Uniform2754.LightSixAmount
