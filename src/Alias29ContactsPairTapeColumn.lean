import Alias29ContactsPairTapeQuick
namespace Alias29.PairLite.Tape
open FastRows
def width (b n : Nat) := if 5 ≤ b then 330+15*n else if b≤2 then 330+24*n else 330+34*n
def lowCol (D s den n : Nat) (L : Nat → Nat → Nat) :=
  acc (fun d => if d<D then
    (acc (fun e => (L d e) <<< (s*(D-1-e))) (d+1) * den^(n-d)) <<< (s*(D*(D-1-d)))
    else 0) (n+1)
def highCol (D s den n : Nat) (U : Nat → Nat) :=
  acc (fun d => if d<D then 0 else (U d * den^(n-d)) <<< (s*(n-d))) (n+1)
def field (s a t : Nat) := (a >>> (s*t)) % 2^s
def compose (u b D n y z : Nat) (L : Nat → Nat → Nat) (U : Nat → Nat) :=
  let s := width b n
  let R := 2^s
  let M := localMass u b n y z
  let h := den u b
  let cap := M 1 1
  let low := lowCol D 0 h n L
  let high := highCol D 0 h n U
  if cap * (1+low+high) < R then
    let left := M (R^(D+1)) (R^D)
    let right := M R R
    let H := if high=0 then 0 else field s (right * highCol D s h n U) n
    roundUp (field s (left * lowCol D s h n L) (D*D-1) + H) (h^n)
  else
    let C := 1+cap
    bottom h (fun d => if d<D then
      acc (fun e => (M (C^(D+1)) (C^D) / C^(D*d+e) % C)*L d e) (d+1)
      else (M C C / C^d % C)*U d) n
def bundle (A : Cells) (u b q D : Nat) (B : Rates) (f k x y z : Nat) :=
  let n := q-k-size x
  compose u b D n y z (fun d e => charge A u b B false false f k x (clipped n d y) d e)
    (tailCost A u b B f k)
end Alias29.PairLite.Tape
