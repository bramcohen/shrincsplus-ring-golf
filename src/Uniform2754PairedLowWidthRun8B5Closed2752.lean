import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B6.result
def raw := trimStage Profile17B7.data 8 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+7.++''$O'+''$O'7)P$#..)#))**#':$$Q*'$$#O$9#P'$*$#8$$#;--&'&&%&$&:%%P%'%%(h'7*'$$(#&&%&%%(hP$%$(h%%($((iP7j/(m'7)''$$P$'$'(P$$*$$#(#))*#*#8$:S#$#Q(#(#T;(#<..)1))**#):R*#**#@))*8P**##*jQ:*#E&&%&%&%%(P8(%#%7$O#(Q#%(iO/%/$R(#(j/(#(kPD'7*'$7P$8((#$7#$(#7**#;$7(7R#;(hT#E%:#(P/%//#7//#(#9%%(#(Q/(#(#TM>&h$%$(Oh(($(i$h;((TiMG%%(8P//"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
