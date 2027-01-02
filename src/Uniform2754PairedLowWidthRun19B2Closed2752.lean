import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 2 WidthRun19B3.result
def mask : Nat := (eval% MaskColumns.widthMask "S9NPrGx7CW@E2PTVIm?JR|w_h)J<T@CiKJ~Et%L)WC}?x#47ZP^uTLgZ|hj$OquEEfmd7=OZP?3H0E|p*iVnnB!V}@DI?x>KE;I0`:7)TT0d2a#bZ+")
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
