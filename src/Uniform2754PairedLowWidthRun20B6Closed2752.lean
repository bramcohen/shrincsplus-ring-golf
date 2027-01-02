import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B7.result
def raw := trimStage Profile28B7.data 20 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+7.+8'P8'Q')+'8..)#.)7*++'+7'7P)'8$':$7P$'$7#O$8#7-7+--&7O&-R&O'&8%++'*'7$$--&>$O%%$O%&%T$&%%$(&%O%$((#++')'9P=$*O$7)7#)*7#':$7O$*'$7(P8((#P($((##$$(7#8..)1.)8P)R8#))*711#;.)9*7))*#)**##P9P**#*#8**#;--&F%%O%%$O&$&%%$P%&7%7P$&%%$(%:(7&O(%(7#%%(8i++')'9P=$*'$8*)*#*#8'7$'$8O$#$((##'$9#7$$(#$#R#;&&%&7%7Q%?(7P#%$O#P8O(O/(%jO(8iP#(j((n-&$j$i%&i$h$#%$h#$$(#$#8&&%$%$k(#(#8kQ((#;(#n&%%&%7(Q7(7h(#((#7O#OjO((/(P//#;((U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(20+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 20 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B6
