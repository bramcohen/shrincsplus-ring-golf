import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B8.result
def raw := trimStage Profile17B7.data 12 8 7 source
def mask : Nat := eval% MaskColumns.decMask "++'.++'7P+'8$'7)O$$#..)#))**#':$$Q*'$$#P$8#R#$#8$$#;--&'&&%&$&:R%$%%h('7#'$$(#&&%&%%(hP$%$((#%%($((iO$(k%(m'7)''$$(O$'R$7*$$#(#))*#*#8'$9#(#$7#$#8O#(#T;(#<..)1))*7):O#O*#**#@))*8P**##*jQ:V>&&%&7%%(Q%%/O%7$O#(#&&%#%((h%:#(P(#%(i%/#(kP;(n'7*'$7(O$9(#$7#$(#7**#;$9(R#;$(T(#E%:((P/%/%#O//#;%%(#(Q//#(#R(mM8&&%$%$k$(%(#7$%h(j((O:%$O(Q(#M?%%(8Q/##(#J("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 7 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B7
