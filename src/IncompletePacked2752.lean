import Mathlib.Tactic.Eval

namespace IncompletePacked2752
set_option autoImplicit false

def rows (n w keys bank : Nat) : Nat :=
  (List.range n).foldr (fun i acc =>
    let k := (keys >>> (w*i)) % (2^w)
    ((bank >>> (192*k)) % (2^192)) + (acc <<< 192)) 0

def pairs (n a b word : Nat) : Nat :=
  (List.range n).foldr (fun i acc =>
    let v := word >>> ((a+b)*i)
    v % (2^a) + (((v >>> a) % (2^b)) <<< 96) + (acc <<< 128)) 0

end IncompletePacked2752
