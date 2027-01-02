import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B3.result
def raw := trimStage Profile28B7.data 19 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "S9NPrGx7CW@E2PTVIm?JR|w_h)J<T@CiKJ~Et%L)WC}?x#47ZP^uTLgZ|hj$OquEEfmd7=OZP?3H0E|p*iVnnB!V}@DI?x>KE;I0`-7)TT0d2a#bZ+")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
