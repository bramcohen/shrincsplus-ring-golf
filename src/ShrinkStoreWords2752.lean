namespace ShrinkStoreWords2752
set_option autoImplicit false

def field (a b c d prev z : Nat) : Nat × Nat :=
  let w := match z % 4 with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  let v := (z >>> 2) % (1 <<< w)
  (if v % 2 == 0 then prev + v/2 else prev - (v+1)/2, z >>> (2+w))

def tagLoop : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | n+1, x, y, k, z =>
    if z%2 == 0 then tagLoop n x y k (z >>> 1) <<< 53 else
    let (u,s) := field 8 12 15 21 x (z >>> 1)
    if s%2 == 0 then
      (1 <<< 52) + u + (tagLoop n u y k (s >>> 1) <<< 53)
    else
      let (v,t) := field 6 10 13 21 y (s >>> 1)
      let (j,r) := field 0 3 7 13 k t
      (1 <<< 52) + u + (v <<< 20) + (j <<< 40) + (tagLoop n u v j r <<< 53)

def tags (z : Nat) := tagLoop 512 0 0 0 z

def drops : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, x, _, z => (x,z)
  | n+1, x, prev, z =>
    let fresh := (n+1)%6 == 0
    let w := if fresh then z%32 else prev
    let s := if fresh then z >>> 5 else z
    let d := s % (1 <<< w)
    let (rest,t) := drops n (x-d) w (s >>> w)
    (x + (rest <<< 21), t)

def protoLoop : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z =>
    let (v,t) := drops 48 ((z%2) <<< 20) 0 (z >>> 1)
    v + (protoLoop n t <<< 1029)

def protos (z : Nat) := protoLoop 64 z

end ShrinkStoreWords2752
