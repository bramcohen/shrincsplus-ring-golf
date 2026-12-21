import Std

namespace Uniform2754.ForestEval
abbrev Place := Nat × Int

def tiles (L : Nat) : List Place :=
  ((List.range (L+1)).map fun (i : Nat) => ((0:Nat),(i:Int))) ++
    ((List.range (2*L+1)).map fun (i : Nat) => ((1:Nat),(i:Int)))

def left (z : Place) : Int := max 0 ((2*z.2-1)*2^(2-z.1-1))
def right (L : Nat) (z : Place) : Int := min (L*2^2) ((2*z.2+1)*2^(2-z.1-1))

def evalTwo (L : Nat) (gap : Int) (x : Nat) : Nat → Int → Int → Bool → Nat
  | 0, _, y, need => if (L:Int)*2^2 ≤ y+gap ∧ need = false then 1 else 0
  | c+1, l, y, need =>
    if (L:Int)*2^2 ≤ y+gap then 0 else
    ((tiles L).map fun z =>
      if l < left z ∧ left z ≤ y+gap ∧ y < right L z then
        evalTwo L gap x c (y+gap) (right L z) (need && decide (z.1+1 ≠ 2)) *
          (1+z.1*x)
      else 0).sum

#print axioms evalTwo
end Uniform2754.ForestEval
