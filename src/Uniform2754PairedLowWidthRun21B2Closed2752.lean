import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B3.result
def raw := trimStage Profile28B7.data 21 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4Y3z@Ga_;S<0xo)ve;M9fFOk5tActhTCL_xGpLsqi3^ns*BY;EH25^*>g{X_4JeUy`Y2@_cJEK<iw3;;d1Et-jYrQQ=<G&~jQPigY")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
