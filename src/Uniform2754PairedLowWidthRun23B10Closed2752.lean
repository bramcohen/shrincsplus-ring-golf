import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 23)
def raw := trimStage Profile28B9.data 23 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "J{@nwtGu)(X}{y4sJzifi2vpHdH5y^Zt#<Ix5!nM940{cF7e2@k!V}A}{&rtW&V0W0B1f)=>e5rfq8r?z38e|!jOxzu}2AOJm|Zm4v2L}5OtwbNIt30C(mu6AA{~Q#LZme%gOQC3FGA0>M^t9z=jlI^Qd`JLejJ")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
