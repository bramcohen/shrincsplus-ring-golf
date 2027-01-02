import Mathlib.Tactic.Eval
namespace ShrinkCostDiff2752
set_option autoImplicit false

def loop : Nat → Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _, _, _ => []
  | n+1, x, y, i, old, z =>
    let w := if i == 0 then z%128 else old
    let s := if i == 0 then z >>> 7 else z
    let e := s % (1 <<< w)
    let v := (if e%2 == 0 then 2*x + e/2 else 2*x - (e/2+1)) - y
    v :: loop n v x ((i+1)%8) w (s >>> w)

def read (n z : Nat) := loop n (2^64) (2^64) 0 0 z

def decB89 (s : String) : Nat :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0

def readB89 (n : Nat) (s : String) := read n (decB89 s)
end ShrinkCostDiff2752
