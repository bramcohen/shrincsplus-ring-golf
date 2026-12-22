import Uniform2754OrderedGapBook
namespace Alias29.PairLite.Replay

def expRow (a b start : Nat) : Nat → Nat
  | 0 => start
  | r+1 => Book.rounded (Nat.mul (expRow a b start r) a) (Nat.mul b (r+1))

def weights (a b : Nat) := expRow a b (2^124)

def propagate (n v : Nat) := expRow (2*n+12) 128 (Nat.mul v (2^102))

def update (fresh skipped : Nat) := Book.rounded (Nat.add (Nat.mul fresh 32) skipped) (2^107)

end Alias29.PairLite.Replay
