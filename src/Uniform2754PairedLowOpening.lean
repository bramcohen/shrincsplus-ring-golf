import Uniform2754PairedLowSelect
import Uniform2754PairedLowMixed
namespace Alias29.PairLite.Tape.P1
def opening (u q D : Nat) (C : Rates) :=
  start u q false (jointStep u 0 q D (joinedStep u 1 q D C))
end Alias29.PairLite.Tape.P1
