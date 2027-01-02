import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B3.result
def raw := trimStage Profile28B7.data 19 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "S9NPrGx7CW@E2PTVIm?JR|w_h)J<T@CiKJ~Et%L)WC}?x#47ZP^uTLgZ|hj$OquEEfmd7=OZP?3H0E|p*iVnnB!V}@DI?x>KE;I0`:7)TT0d2a#bZ+")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem broadOK : wideTest 19 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
