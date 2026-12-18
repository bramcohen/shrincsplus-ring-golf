import Uniform2754PairedLowJoined
namespace Alias29.PairLite.Tape.P1
def wideTest (q : Nat) (B : Rates) (V : Nat) :=
  (List.range (q+1)).all fun k =>
    (List.range 3).all fun f => decide (B true f k 0 0 0 = digit V f k)
def carry (q : Nat) (B : Rates) (V : Nat) : Rates := fun w f k x y z =>
  if w=true ∧ f<3 ∧ k≤q ∧ x=0 ∧ y=0 ∧ z=0 then digit V f k else B w f k x y z
def packed (q : Nat) (B : Rates) (C : Columns) (V : Nat) :=
  memo (carry q (lookup C B) V)
end Alias29.PairLite.Tape.P1
