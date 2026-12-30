import Mathlib.Tactic.Eval
namespace ShrinkRowBits2752
set_option autoImplicit false

def loop (o : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, i, z =>
    let k := (o >>> (8*i))
    let w := 8*((k >>> 8)%256 - k%256)
    let j := (i+1)%13
    if z%2 == 0 then loop o n j (z >>> 1) <<< w else
    let t := (z >>> 1)%256
    let b := (z >>> 9)%256
    let a := (z >>> 17)%(1 <<< b)
    ((2*a+1) <<< t) + (loop o n j (z >>> (17+b)) <<< w)

def read (n o z : Nat) := loop o ((n+1)*(n+2)/2*13) 0 z
end ShrinkRowBits2752
