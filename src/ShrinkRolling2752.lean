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

def b90 (s : String) : Nat :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 36 else v - 37
    acc * 90 + d) 0

def ledgerB90 (xs : List (Nat × String)) := xs.map fun p => row p.1 (b90 p.2)
end ShrinkRolling2752
