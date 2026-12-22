import Uniform2754LightCost

/-! UNTESTED. Init-only form of the stage-six amount `prefixAmount 3 ordinary wild fee`. The three inputs are
flat functions on natural numbers: `ord k x y z a b t`, `wild k` and `fee k x y z a b t`. `sixAmount q` is
the nested `sumTo` over the marked states with the term `n * fee` where `n = ord + wild`, and `0` when `n = 0`.
No project import beyond `LightCost`, no Mathlib. No `sorry`. -/
namespace Uniform2754.LightSixAmount
open Uniform2754.LightCost

def sixTerm (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (k x y z a b t : Nat) : Nat :=
  let n := ord k x y z a b t + wild k
  if n == 0 then 0 else n * fee k x y z a b t

def sixAmount (q : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  sumTo (fun k => sumTo (fun x =>
    sumTo (fun y => sumTo (fun z =>
      sumTo (fun a => sumTo (fun b =>
        sumTo (fun t => sixTerm ord wild fee k x y z a b t)
          (if z == 0 then 1 else 2)) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2))
      (q+1-k-x-y)) (q+1-k-x)) (q+1-k)) (q+1)

#print axioms sixAmount
end Uniform2754.LightSixAmount
