import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B8.result
def raw := trimStage Profile17B7.data 15 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$'$//)#)8*#+':$'$'8*'$8#O$9#8V$$(#$#9..&'&9%P;%&&%'O%%$'8*'$8(&;%%P%$&g(#&%9gQ$(%((g%%(8i'8)''$8P9R$*$$($#))*#**#8''$9($Q#$(#8$$($(T#(#9((#<//)2)8**P9*8))*#)**#@))**)**P**#*#9*W#<*#=&;%%$O%S%O9((#&O(%$Q%:P%8(%((gO(9hP#(i((l'8*''$8P$'$8($'$#$$(##**##*#9''$9(O$$(#(#9O#T(O;(#=&&%9($#%;((P(9#8P#(iP9R#k(#=(m?h$%$$(Th$g#(#9((#<jQ((g;VH%%((%(T8P((#<X"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B7
