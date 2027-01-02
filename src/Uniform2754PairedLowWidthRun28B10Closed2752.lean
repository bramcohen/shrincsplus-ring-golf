import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 28)
def raw := trimStage Profile28B9.data 28 9 10 source
def mask : Nat := eval% MaskColumns.decMask "++')':P>$*O$8)8#)*8#';$8O$*'$8#P9(R#$#$##$$##(#9&8'&9$P9%&%O%$%8g''$#'$8(&&%&8%%$P(%g((%:g(#O$(%((gO(8i''$*''$8P'R8(#$$((#**##*#9''$9($#$8#$#(#P(9#Q##(#9((O;)8#)*9P*R*)*#*#B))*:O**##*#9ZD&&%&8%%$P%Q:$%%(8%&$#%(8#%;0%(P(%(8#O((0(hP#(i0(l''$*'$9P$R8(#$((#8*#<$'$9((O$##(#9O(S((#E%;0$(T((0%((0(#8%O#(iP(0(Sk00#<x&$(%$$(iP(9g#(#:(#<i$i((#<VH%%(g((U#8((#<V00O(Qg"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
