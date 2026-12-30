import Uniform2754PairedLowProfile28B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.ClosedProfile28B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 750000
theorem highOK4 : ∀ (k : Fin 2) (d : Fin 29) (i : Bool),
    17 < k.val+4+d.val → k.val+4+d.val ≤ 28 →
    coversMatrix 16 7 (k.val+4) d.val i (high (k.val+4) d.val i).1
      (high (k.val+4) d.val i).2 = true := by decide +kernel
#print axioms highOK4
end Alias29.PairLite.Tape.P1.Compact.ClosedProfile28B7
