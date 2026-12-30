namespace ShrinkProto2752
set_option autoImplicit false

def unpackDrops (group : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, v, _, _ => v
  | n+1, j, v, width, z =>
    let fresh := j % group == 0
    let w := if fresh then z % 32 else width
    let t := if fresh then z >>> 5 else z
    let d := t % (1 <<< w)
    v + (unpackDrops group n (j+1) (v-d) w (t >>> w) <<< 21)

def restore (group offsets packed i : Nat) :=
  let pos := (offsets >>> (16*i)) % 65536
  let z := packed >>> pos
  unpackDrops group 48 0 ((z % 2) <<< 20) 0 (z >>> 1)

theorem fork (i k : Nat) (f : Nat → Nat) {a b c d : Nat}
    (left : a = f c) (right : b = f d) :
    (if i < k then a else b) = f (if i < k then c else d) := by
  split <;> assumption

#print axioms fork
end ShrinkProto2752
