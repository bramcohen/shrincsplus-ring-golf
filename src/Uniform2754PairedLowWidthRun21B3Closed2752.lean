import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B4.result
def raw := trimStage Profile28B7.data 21 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "C<waa^|t$+<G5eoSL_LQx21E%hQC5tL7*UZ#HY;@@twlO8F=Sg0Ed?frjWK<z~8s*G|ApML$S4qA;5OpfW*Js#H9h5OL*lfkJo#0Ht?{e`XfWMWhe_0|)?1cPqeISMSbuokDm^Js@6D7M>s1JI0t|q~0h+rmwKY6F>)1@z=V0i!Ml0tj@L$V;>p|7WG&GmqT9kUW5V+nUo#>vdrMn?SQF3")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 fits6)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
