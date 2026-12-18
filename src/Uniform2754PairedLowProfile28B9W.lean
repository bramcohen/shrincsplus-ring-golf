import Uniform2754PairedLowProfile28B9
namespace Alias29.PairLite.Tape.P1.Compact.Profile28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 750000
theorem wideOK : ∀ (k d : Fin 29) (i : Bool), 17 < k.val+d.val → k.val+d.val ≤ 28 →
    wide k.val d.val i = (capital registered 16 9 k.val d.val true i,
      slab registered 16 9 k.val d.val true i) := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Profile28B9
