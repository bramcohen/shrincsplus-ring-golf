import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B8.result
def raw := trimStage Profile17B7.data 14 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$$*//)#))**#+':$8'8*'$8#O$9#8P*$*P$$#<..&'&9$.&:%&%&&%'P$('8*'$8#&&%&8%%(P$%g(#%:i&%$(%(P%%#((i'8)''$8P9R$*$$((#))*#*#9''$9((Q#$(#8$$(8#R##R((O;//)2)8**P9*8))*#)**#@))**)**O*8#*#9O#<V?&;%%$O%&%P(%8$%%((#&&%#%$(g%;((Q(%(hO(9S#(i((l'8*'$9P$Q($'$#$(#8**#<'$:P$$##(#T;((T?&%:((#%;#Q#(8hO(#(iP9Q0g;(#^o&%$%$kQ##$%(#(#9((#<jQ((uH%%((%(T8P((#<X"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B7
