import Uniform2754ChainCompactHighQ30Packed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U16
def read208 (z i : Nat) := (z >>> (208*i)) % 2^208
def read416 (z i : Nat) := (z >>> (416*i)) % 2^416
def localWords (i : Nat) := Compact.PackedCandidate.sQ30B1U16.1[i]?.getD 0
def tailWords (i : Nat) := Compact.PackedCandidate.sQ30B1U16.2.1[i]?.getD 0
def wideWord := Compact.PackedCandidate.sQ30B1U16.2.2

def output : Rates := fun w f k x y z =>
  if w then read208 wideWord (k*3+f)
  else read208 (localWords (k*1+y)) (3*x+3*z+f)
def tails : Arrivals := fun f k d => read416 (tailWords k) (3*d+f)
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U16
