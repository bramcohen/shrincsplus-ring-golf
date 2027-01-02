import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 27)
def raw := trimStage Profile28B9.data 27 9 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$*))*#)*8#';$8O$*'$$*#P9((Q#$#(##$$##(#9&8'&&%&$P9O%O%$%8$(''$#'$8(&&%&&%8$P(%g((%:iO$(%(hO(8i''$*'$8(P'8O9(#$$((#**##*#9$;($P(#$#9P9R##(#9((O;)8#)*8Q*Q8)*#*#B))*:O**##*iZD&&%&8%%$P?$O(8O$#%(8#O:0$(P(%((gO((0(hP#(i0(l''$*'$8(P$Q9(#$((#8*#<$;(Q##(#9V((OD%;0((V0%((0(#8%O#(iP(0(Rl0(O;x&$(%$(jS(%##(#:(O;i8P((g;VH%%(g((S0(#8((g;V00O("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
