import Alias29ContactsPairTapeLoop
namespace Alias29.PairLite.Tape
open FastRows
def memo (B : Rates) : Rates := fun w f k x y z =>
  let g := fun a => canon f (fun f' => canon k (fun k' => canon x (fun x' => canon y
    (fun y' => canon z (fun z' => B a f' k' x' y' z')))))
  if w then g true else g false
def small (A : Cells) (u q D : Nat) : Nat → Rates
  | 0 => memo (finish q)
  | n+1 => memo (step A u (10-n) q D (small A u q D n))
def smallTotal (A : Cells) (u q D : Nat) (seen : Bool) :=
  start u q seen (small A u q D 11)
end Alias29.PairLite.Tape
