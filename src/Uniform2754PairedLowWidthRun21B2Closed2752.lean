import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 2 WidthRun21B3.result
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4Y3z@Ga_;S<0xo)ve;M9fFOk5tActhTCL_xGpLsqi3^ns*BY;EH25^*>g{X_4JeUy`Y2@_cJEK<iw3;;d1Et:jYrQQ=<G&~jQPigY")
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
