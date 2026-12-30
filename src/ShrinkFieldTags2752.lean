import Mathlib.Tactic.Eval
namespace ShrinkFieldTags2752
set_option autoImplicit false

def loop (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, prev, z =>
    let s := z >>> 2
    let (v,t) := match z%4 with
      | 0 => (0,s)
      | 1 => (2^48,s)
      | 2 => (prev,s)
      | _ =>
        let b := if w == 49 then 49 else s%256
        let u := if w == 49 then s else s >>> 8
        (u%(1 <<< b), u >>> b)
    v + (loop w n v t <<< w)

def read (w n z : Nat) := loop w n 0 z
end ShrinkFieldTags2752
