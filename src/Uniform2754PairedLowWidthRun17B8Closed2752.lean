import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B9.result
def raw := stage Profile17B9.data 17 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+'Q9)''$8)/)#))**#';$8P*'$8#O$9#8P*$*P$$##(#9..&'&9$.&:%&%&&%$P$('8#'$8(&&%&8%%$P$&g(#%:gO&%$(%((g%%(8i'8)''$8P9P$'$*$$((#))*#*#9''$9($Q#$(#8$$(9S#(#9((#<//)#))*8/):P))*#)**#@))**)**O**##*#9ZD&;%%$O%S%8$%%((#&&%#%$Q%:P%8(%((gO(9hP#(i((l'8*'$9O$$Q($O#$((##**#<''$9(O$$##(#9V((OD%;($U(P(9#8P#(iP9Rl(#=w&&%$%$$(iPh$g#(#9((#<jQ((g;VH%%((%(T8P((#<X"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
