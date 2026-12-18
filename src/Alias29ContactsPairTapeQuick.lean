import Alias29ContactsPairTapeCanon
namespace Alias29.PairLite.Tape
open FastRows
def skip (a b : Nat) : Nat := if a=0 then 0 else a*b
def short (A : Cells) (u b q D : Nat) (B : Rates) (f k x y z : Nat) :=
  let n := q-k-size x
  let M := localMass u b n y z
  let R := 1+M 1 1
  let L := M (R^(D+1)) (R^D)
  let H := M R R
  bottom (den u b) (fun d => if d<D then
      acc (fun e => skip (L / R^(D*d+e) % R)
        (charge A u b B false false f k x (clipped n d y) d e)) (d+1)
    else skip (H / R^d % R) (tailCost A u b B f k d)) n
def quick (A : Cells) (u q D : Nat) : Nat → Rates
  | 0 => memo (finish q)
  | n+1 => memo (fun w f k x y z => if w then broad A u (10-n) q (quick A u q D n) f k
    else short A u (10-n) q D (quick A u q D n) f k x y z)
def quickTotal (A : Cells) (u q D : Nat) (seen : Bool) :=
  start u q seen (quick A u q D 11)
end Alias29.PairLite.Tape
