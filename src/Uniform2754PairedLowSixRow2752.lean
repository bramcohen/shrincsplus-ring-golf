import Uniform2754PairedLowJoined
namespace Alias29.PairLite.Tape.P1.Slim
def row6 (s : Nat) (G : Gain) (j : Nat) :=
  let pair := fun t => (G false t j <<< s) + G true t j
  (pair 0 <<< (4*s)) + (pair 1 <<< (2*s)) + pair 2
def six (s : Nat) (G : Gain) : Nat → Nat
  | 0 => 0
  | j+1 => (six s G j <<< (6*s)) + row6 s G j
end Alias29.PairLite.Tape.P1.Slim
