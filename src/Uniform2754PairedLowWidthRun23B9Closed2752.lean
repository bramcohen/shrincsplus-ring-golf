import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B10.result
def raw := trimStage Profile28B9.data 23 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P++'<)''$8)/)#)*8#';$'$P*'$8#O$;Q*P##$8#$#9..&'&:P;%&&%$O%%$'8#'$8(&;%%$O%$&h(&%9$((#&&$(%((g%%(9h'8)''$8P9P$'$*$$((#))*#*#9''$9($Q#$((##$$($((#R#$#Q(#<)/)#))*8);R*#*8#@))**)**O**##*#9ZD&;%%$O%R8O$%%($(&O#%$$(#P90$(%8(%((gO((0(hP#(i%(l'8*'$9P$R$'$#$((##**#<''$9((#$$##(#9O(T(#<(#=%&%90$(%;0(P((0(#8P#$iP00(Sk0(#<(U?&g$%$$((S(8$g#(#9((#<h($i((#<VH%%((%((S0(#8((#<V00T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
