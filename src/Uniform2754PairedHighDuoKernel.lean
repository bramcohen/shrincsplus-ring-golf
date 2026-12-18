import Uniform2754PairedHighMass
namespace Alias29.PairLite.Tape.P2Kernel.Tile
def checkPair (u b q D : Nat) (B C : Rates) (A : Arrivals) (k : Nat) :=
  (List.range 9).all fun x => [1,2].all fun f =>
    (List.range (if b ≤ 1 then 1 else 9)).all fun y =>
      (List.range (if b ≤ 2 then 1 else 9)).all fun z =>
        decide (cell u b q D B A k x f y z ≤ C false f k x y z)
end Alias29.PairLite.Tape.P2Kernel.Tile
