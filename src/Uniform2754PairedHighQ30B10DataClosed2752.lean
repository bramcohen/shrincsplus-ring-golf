import Uniform2754ChainCompactHighQ30Closed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
def read208 (z i : Nat) := (z >>> (208*i)) % 2^208
def read416 (z i : Nat) := (z >>> (416*i)) % 2^416
def localWords (i : Nat) := Compact.ClosedGenerated.sQ30B10.1[i]?.getD 0
def tailWords (i : Nat) := Compact.ClosedGenerated.sQ30B10.2.1[i]?.getD 0
def wideWord := Compact.ClosedGenerated.sQ30B10.2.2

def output : Rates := fun w f k x y z =>
  if w then read208 wideWord (k*3+f)
  else read208 (localWords (k*9+y)) (27*x+3*z+f)
def tails : Arrivals := fun f k d => read416 (tailWords k) (3*d+f)
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
