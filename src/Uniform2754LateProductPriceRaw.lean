import Mathlib.Data.Nat.Factorial.Basic
import Uniform2754LateProductData
import Uniform2754LateProductDigits

namespace Uniform2754.LateProduct

/-- Evaluate the coefficient polynomial with one 96-bit digit per degree. -/
def encodeWeights : List Nat → Nat
  | [] => 1
  | a :: xs => (1 + 2^96*a) * encodeWeights xs

def weightList (n h m a : Nat) :=
  (List.range n).map fun i => if i<h then 8 else if i<m then 4 else if i<a then 2 else 1

def scanPrice (v : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | d+1 =>
    let z := d.factorial * Digits.get (2^96) x d
    max (scanPrice v x d) ((2*v d*2^176*z + (2048^d-1)) / 2048^d)

def rawPrice (n u c h m a : Nat) :=
  scanPrice (V n u c) (encodeWeights (weightList n h m a)) (n+1)

end Uniform2754.LateProduct
