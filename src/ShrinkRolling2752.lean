import Mathlib.Tactic.Eval
namespace ShrinkRolling2752
set_option autoImplicit false

def row : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z =>
    let b := if (z >>> 8)%2 == 0 then 53 else 98
    let m := (z >>> 9)%(1 <<< b)
    (m <<< (z%256)) :: row n (z >>> (9+b))

def ledger (xs : List (Nat × Nat)) := xs.map fun p => row p.1 p.2
end ShrinkRolling2752
