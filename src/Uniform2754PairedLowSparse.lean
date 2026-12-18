import Alias29ContactsPairRegistry
import Alias29ContactsPairTapeQuick
import Alias29FastTerminal
namespace Alias29.PairLite.Tape.P1
open FastRows
def sparse (A : Cells) (u b : Nat) (B : Rates) (f k x y d e : Nat) :=
  let w := weights A u b k d false (decide (f=2)) e
  let g := flat (gain B false f (k+d) x y)
  if e ≤ d then
    roundUp (acc (fun j => skip (w j) (g j)) (nr k d)) (unit b (k+d))
  else charge A u b B false false f k x y d e
def row (A : Cells) (u b q D : Nat) (B : Rates) (f k x y z : Nat) :=
  let n := q-k-size x
  let M := localMass u b n y z
  let R := 1+M 1 1
  let L := M (R^(D+1)) (R^D)
  let H := M R R
  bottom (den u b) (fun d => if d<D then
      acc (fun e => skip (L / R^(D*d+e) % R)
        (canon (clipped n d y) (fun r => sparse A u b B f k x r d e))) (d+1)
    else skip (H / R^d % R) (tailCost A u b B f k d)) n
def sparseRoll (A : Cells) (u q D : Nat) : Nat → Rates
  | 0 => memo (fastFinish q)
  | n+1 => memo (fun w f k x y z => if w then broad A u (10-n) q (sparseRoll A u q D n) f k
    else row A u (10-n) q D (sparseRoll A u q D n) f k x y z)
def total (u q D : Nat) := start u q false (sparseRoll registered u q D 11)
end Alias29.PairLite.Tape.P1
