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

def b90 (s : String) : Nat :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38
    acc * 89 + d) 0

def readB90 (w n : Nat) (s : String) := loop w n 0 (b90 s)
end ShrinkFieldTags2752
