import Alias29ContactsPairTapeCanon
namespace Alias29.PairLite.Tape
open FastRows
def fastEnd (k : Nat) (i : Bool) : List Nat → Nat → Nat
  | [],r => cellInt k i r
  | j::L,r => (2048-6*j)*fastEnd k i L r +
      6*j*canon (min 4 (r+1)) (fun t => fastEnd k i L t)
def fastFinish (q : Nat) : Rates := fun w f k x y z =>
  let n := q-k-size x
  let L := if w then broadRates (q-k) else endRates n y z
  let g := if f=2 then (if w then 64*(q-k)*(q-k-1) else mass n y z 1 ^ 2 - mass n y z 2)
    else if f=1 then 2048^2 else 0
  roundUp (g*fastEnd k (decide (f=2)) L 0*2^192) (2048^2*(2048^L.length * cellDen))
end Alias29.PairLite.Tape
