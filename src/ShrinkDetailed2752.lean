import Mathlib.Tactic.Eval
namespace ShrinkDetailed2752

def read : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z =>
    let t := z % 256
    let b := (z >>> 8) % 256
    let v := (z >>> 16) % (2^b)
    (v <<< t) + (read n (z >>> (16+b)) <<< 160)

def unpack (l : List Nat) :=
  l.zipIdx.map fun (z, q) => read q z <<< 160
end ShrinkDetailed2752
