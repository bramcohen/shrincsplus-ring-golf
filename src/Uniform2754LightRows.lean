import Uniform2754LightCost
import Uniform2754ChainRadiusProofJointShiftLight

/-! UNTESTED. Check one load-seven matrix slice. The supplied words are
indexed by the two arrival counts, outgoing bit and tag. The count varies
fastest inside a row. No heavy matrix imports are needed for a data check. -/
namespace Uniform2754.LightRows
open Uniform2754.LightCost

abbrev Words := Nat → Nat → Bool → Fin 4 → Nat

def lane (M : Words) (k e l j : Nat) : Nat :=
  let size := k + (e+l) + 1
  let group := j / size
  let word := M e l (decide (group / 4 = 1)) ⟨group % 4, Nat.mod_lt _ (by decide)⟩
  if e+l ≤ 5 then
    AgeWords.read 512 (j % size) (AgeWords.read 14848 k word)
  else
    AgeWords.read 768 (j % size) (AgeWords.read 22272 k word)

def packed (size : Nat) (f : Nat → Nat) :=
  sumTo (fun j => f j <<< (448*j)) size

def check (M : Words) (row : Nat → Nat) (k : Nat) : Bool :=
  (List.range (8-k)).all fun n =>
    (List.range (n+1)).all fun e =>
      let f := lane M k e (n-e)
      let size := (k+n+1)*8
      decide (row (8*n+e) = packed size f) && decide (sumTo f size ≤ 2^152)

#print axioms check
end Uniform2754.LightRows
