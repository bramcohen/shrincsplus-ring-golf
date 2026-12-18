import Alias29ContactsPairTapeEnd
namespace Alias29.PairLite.Tape
open FastRows
def step (A : Cells) (u b q D : Nat) (B : Rates) : Rates := fun w f k x y z =>
  if w then broad A u b q B f k else price A u b q D B f k x y z
def roll (A : Cells) (u q D : Nat) : Nat → Rates
  | 0 => finish q
  | n+1 => step A u (10-n) q D (roll A u q D n)
def bill (A : Cells) (u q D b : Nat) := roll A u q D (11-b)
def start (u q : Nat) (seen : Bool) (B : Rates) :=
  acc (fun k => choose q k * ((u-1)^(q-k) * guarded B false (flag false seen) k 0 0 0)) (q+1)
def result (A : Cells) (u q D : Nat) (seen : Bool) :=
  start u q seen (bill A u q D 0)
end Alias29.PairLite.Tape
