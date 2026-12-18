import Uniform2754PairedLowCache
import Alias29ContactsPairTapeShared
namespace Alias29.PairLite.Tape.P1
open FastRows
def mixed (u b q D : Nat) (B : Rates) (f k x y z : Nat) :=
  let n := q-k-size x
  let M := localMass u b n y z
  let R := 1+M 1 1
  let L := M (R^(D+1)) (R^D)
  let H := M R R
  bottom (den u b) (fun d => if d<D then
      acc (fun e => skip (L / R^(D*d+e) % R)
        (canon (clipped n d y) (fun r =>
          if 7 ≤ k+d then sharing registered u b B false false f k x r d e
          else sparse registered u b B f k x r d e))) (d+1)
    else skip (H / R^d % R) (peak (sharing registered u b B false true f k 0 0 d) d)) n
def jointStep (u b q D : Nat) (B : Rates) := memo (fun w f k x y z =>
  if w then broad registered u b q B f k else mixed u b q D B f k x y z)
end Alias29.PairLite.Tape.P1
