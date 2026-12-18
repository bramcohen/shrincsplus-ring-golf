import Uniform2754PairedLowCache
import Alias29ContactsPairTapeShared
namespace Alias29.PairLite.Tape.P1
def joinedStep (u b q D : Nat) (B : Rates) := memo (fun w f k x y z =>
  if w then broad registered u b q B f k
  else if x<9 ∧ y<9 ∧ z<9 ∧ k+size x+size y+size z ≤ q then joined registered u b q D B f k x y z
  else price registered u b q D B f k x y z)
end Alias29.PairLite.Tape.P1
