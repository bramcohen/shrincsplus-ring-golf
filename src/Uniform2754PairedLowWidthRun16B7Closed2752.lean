import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B8.result
def raw := trimStage Profile17B7.data 16 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R'O)''$'$//)#)8**++'9$'$+''*'$8#''$'$$(R:#O$$*$#9..&'&:P;%&8'O%%$'8*'$8(&;%%$O%$&h(&%9g(#&&%(%((g%%(8i'8)''$'$P9$8O$*$$($#))*#**#8''$9($Q#$((##$$($((#R#(#Q(#<//)2)8**P:O))*#)**#82#<)8*)*8P*#*#9)*T**#<*#=&;%%$X%9($#P(%$$(Q9($O%%(%((g%%(9hP#(i0(l'8*''$8P$'$R$#$$(##**##*#9''$9(O$$(#$#9Q(R(#<(#=&&%90%(%;((#O((0(#8P#$iP00(S#(i((#<V?h$g$((R$h$g#$#9($#<h9P((#<VH%g(%(Q%((0Q((#<V0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 3 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 3 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
