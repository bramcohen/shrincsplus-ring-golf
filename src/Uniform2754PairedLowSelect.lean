import Uniform2754PairedLowCarry
namespace Alias29.PairLite.Tape.P1
abbrev PickRow := Nat → Nat → Nat → Nat → Bool
def retained (C : Columns) : PickRow := fun k x y z => decide (digit (C x y z) 0 k ≠ 0)
def directOrWide (K : PickRow) (B : Rates) : Rates := fun w f k x y z =>
  if w || !(K k x y z) then B true f k 0 0 0 else B false f k x y z
def layer (q : Nat) (B : Rates) (C : Columns) (V : Nat) :=
  memo (directOrWide (retained C) (packed q B C V))
end Alias29.PairLite.Tape.P1
