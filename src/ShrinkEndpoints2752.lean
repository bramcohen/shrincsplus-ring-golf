import Mathlib.Tactic.Eval
namespace ShrinkEndpoints2752
set_option autoImplicit false

abbrev Point := ((Nat × Nat) × Nat) × Int
abbrev Input := List (List (Nat × Int) × List Point)

def beforeKey (a b : Point) : Bool :=
  if a.1.1.1 != b.1.1.1 then decide (a.1.1.1 < b.1.1.1)
  else if a.1.1.2 != b.1.1.2 then decide (a.1.1.2 < b.1.1.2)
  else decide (a.1.2 ≤ b.1.2)

def combine (a : Point) (xs : List Point) : List Point :=
  match xs with
  | [] => [a]
  | b :: bs => if a.1 == b.1 then (a.1, a.2 + b.2) :: bs else a :: xs

def build (xs : Input) : List Point :=
  let ps : List Point := xs.flatMap fun p => p.1.flatMap fun d =>
    p.2.map fun e =>
      let u := e.1.1
      (((min u.1 u.2, max u.1 u.2), d.1 + e.1.2), d.2 * e.2)
  ((ps.mergeSort beforeKey).foldr combine []).filter fun e => e.2 != 0

end ShrinkEndpoints2752
