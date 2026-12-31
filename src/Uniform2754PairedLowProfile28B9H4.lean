import Uniform2754PairedLowProfile28B9
namespace Alias29.PairLite.Tape.P1.Compact.Profile28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 750000
theorem highOK4 : ∀ (k : Fin 2) (d : Fin 29) (i : Bool),
    17 < k.val+4+d.val → k.val+4+d.val ≤ 28 →
    coversMatrix 16 9 (k.val+4) d.val i (high (k.val+4) d.val i).1
      (high (k.val+4) d.val i).2 = true := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Profile28B9

-- probe untimed40 1231
