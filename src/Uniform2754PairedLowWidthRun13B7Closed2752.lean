import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B8.result
def raw := trimStage Profile17B7.data 13 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7O'+'P$'7)''$$*..)#))**#':$$Q*'$$*P$8#7P*$#8$$#;--&'&8$-&9%O&&%'P$('7*'$7#&&%&%7$(P$%h(#%7PiO$($(Qn'7)''$7P8O(O$*$$#(#))*#*#8''$8#(O$$#$(#7$$#(#9P#(Q(#<..)1))*7.)9P))*#*7#?))*8P**##*#T:V>&:%%$O%&%8(%7$O((#&&%#%$(h%:#(P$(%(i%/#(k%%h(Q(n'7*'$7(O$$Q#$7#$(#7**#;'$8(P$$##(#T:((T>%:((P/P#Q#(7iO(#(j%/#(#jPD(U>&&%$%$kP((##$h#(#8((O:%%(#(Q((m(nG%%(8U#9(hC("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
