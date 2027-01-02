import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 2 WidthRun20B3.result
def mask : Nat := (eval% MaskColumns.widthMask "S9NPrGx7CW@E2PTVIm?JR|w_h)J<T@CiKJ~Et%L)WC}?x#47ZP^t{s**1PfQX(#RW<Z_^k4jJEh@I`Po((t*g5xE!XAcYGG=):Z5M|fKETluHVboWx")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B2
