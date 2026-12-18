import Uniform2754PairedLowProfile28B9
namespace Alias29.PairLite.Tape.P1.Compact.Profile28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 750000
theorem lowOK : ∀ (k : Fin 6) (i : Bool), low k.val 8 i =
    (capital registered 16 9 k.val 8 false i,slab registered 16 9 k.val 8 false i) := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Profile28B9
