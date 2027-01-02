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

private def d64 (b : Nat) : Nat :=
  if 65 ≤ b ∧ b ≤ 90 then b - 65
  else if 97 ≤ b ∧ b ≤ 122 then b - 71
  else if 48 ≤ b ∧ b ≤ 57 then b + 4
  else if b = 43 then 62 else 63

def ledger64 (s : String) : List (List Nat) := Id.run do
  let bs := s.toUTF8
  let mut out : Array (List Nat) := #[]
  let mut i := 0
  while i < bs.size do
    let c := bs[i]!.toNat
    let n := if c > 92 then c - 36 else c - 35
    i := i + 1
    let mut z := 0
    while i < bs.size do
      let b := bs[i]!.toNat
      if b = 32 then break
      z := (z <<< 6) + d64 b
      i := i + 1
    out := out.push (row n z)
    if i < bs.size then i := i + 1
  return out.toList
end ShrinkRolling2752
