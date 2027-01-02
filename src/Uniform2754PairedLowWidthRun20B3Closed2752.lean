import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B4.result
def raw := trimStage Profile28B7.data 20 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "S$rh8AiHk1T6`&dVPHn#`DUNNwp>)G^uIS3ioDsAr-R*jo(8i!PZLt#JY1iQANbveM3aS3$|k?Vt7@F*mp_0DH&z++)4`uE*6592>FfB=t*N$YEsG)lsp=z_D;2d~7KrYHq^g^`(h1#wdAYGp3XjQlcm*l{0kmSrW6PF2rpKM#BYYrXF5(?%")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(20+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 20 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 3 = true := by decide +kernel
#print axioms fits5
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits5 fits8)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
