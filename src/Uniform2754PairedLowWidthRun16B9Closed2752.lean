import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B10.result
def raw := trimStage Profile17B9.data 16 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')'8$P:$''$)O$$#)7#)*7#':$$P$*'$$#O$9#P'$#$#8$$#;&7'&&%&$P8%%P%$%%i''$#'$$(#&&%8($(P(%$((#%%($((iPl%(m''$)''$$Q'$8($$(#O#7*7#*#8$:#(P(#$#8$(#(#R$#;(#<)7#)*7Q*R*)*#*#A))*8P**#;W#E&&%&%&%%(P8/O%%/$%$#(#O$#%((hO/%7#(P(#$j%/#(k%(m(n''$*'$7Q9(#$$(#$#9*#;$7($(R#;$(T(#E%:((P/%/%#O//#;%%O(Q//#(#9((mMk$(%$(T(#7($h(j>%$O(QMt(8P//##(#J("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B9
