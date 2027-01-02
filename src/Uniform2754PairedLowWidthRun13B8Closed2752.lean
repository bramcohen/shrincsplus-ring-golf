import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B9.result
def raw := trimStage Profile17B9.data 13 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'.'+''$P:$'7)O$$#)7#)*7#':$$Q*'$$#O$9#P'$#$#8$$#;-&&'&&%&$&:%%P%$%%i''$#'$$(#&&%&%%(hP$%$(h%%($((iPl%(m''$)''$$Q'$Q$7*$$#7*)*#*#8$:R(#$#Q(#(#R$#;(#<)7#))**Q7*R*#**i>))*8P**#;W#E&&%&%&%%(P8/O%%/$%$#(#O$#%((hO/%%$#(P(#(j//#(k%(m(n''$*'$7Q9(#$$(#$#8**#;$7($(R#;$(T(#E%:#(P/%//#7//#;%%O(Q//#(#9((mMk$(%$(S$(i($h(j>%(TMt(8P//"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B8
