import Mathlib.Tactic.Eval

def ShrinkHighWords2752.build (q : Nat) (g : Nat → Nat → Nat) : Nat :=
  (List.range (3 * (q+1))).foldr (fun i r => g (i%3) (i/3) + (r <<< 208)) 0
