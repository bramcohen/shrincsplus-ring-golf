import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B3.result
def raw := trimStage Profile17B7.data 10 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "-8?Q>L?Uj)XlL9}uyd$2@P^oH)=>ee_t<*l9)(PE26>UL58@6ur=x)v(;W9-H9(BG&X8HvndvF6^(&4;LcF4bBtJaj5aGg8qeFn2(+NapC0iVm^")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B2
