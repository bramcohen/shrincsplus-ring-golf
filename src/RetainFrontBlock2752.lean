import RetainFrontProgram2752

namespace RetainFrontFields2752

def largest (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | j+1 => max (largest f j) (f (j+1))

def block (r q z : Nat) (d : Fin 4) (b v : Nat) (big : Bool) (n i : Nat) :=
  let k := q-b
  largest (fun t => rows (r+t) q z d k v big n 0 i) (min r (k-r))

end RetainFrontFields2752
