import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B6.result
def raw := trimStage Profile17B7.data 14 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'+'P8'7O')'8$..)#.)7*++'+'8$P)P$$':$$#P$'$$*P$8#7-7+--&7O&-&<'O%&$++'*''$7&:%%Q$&%%hO%8(hP$%$((#%%i(i++')'8$+'9$O''$*P$#))*#)**##''$'$'$$(P*$7(#$:#7'O#$(P$$#;..)1.)7*P:*)7#)*7#11#;):**P*#**#7P8P**##*#T:-&9%&%&S7O%:(P$&O$Q&%%/%Q$O((#%%/%/$iO$(%(Q/m++')'7$$':$Q$*$7(#*7#*#8''$9(#$7#$(#7O(7#R##R((m&&%&%8(&%9/O%%/$/$#hO%#%(iO/%/%R(#(#8/(#;V>i$&%$$hO8$(i$#$(#7$$##(#k$(%(Q$#l$n(#y8((#%%//%(#7//##(#T:V(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 3 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits3) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
