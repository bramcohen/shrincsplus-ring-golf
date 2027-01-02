import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B9.result
def raw := trimStage Profile28B9.data 20 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$'$//)#)8**++'9$'$'8*'$8#O$'$T$'O#O$$*$#9..&'&:P>%'O%%$'8*'$9&;%%P%$&%%$(P9((#P(%$(g%%(9h'8)''$8P9R$*$$($#))*#**#8''$;Q#$((##$$($((#R#$#Q(#<//)2)8**P:O))*#)**#@)8*)*8P*#*#9)*T**#<*#=&;%8X%90$(P(%$$(#P90%(P(%$((#%%($0(hP#$i%(l'8*''$8P$'$:'$#$$(##**##*#9''$9((#$$(#$#9Q(S#<(#=&&%90%(%;R((0(#8P#%S0%0Sg(i0(#<(U?h$%$8(S(8$g#$#9($#<g(($i((#<W#F%g(%(8O%(P#8((#<V00Tg"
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B8
