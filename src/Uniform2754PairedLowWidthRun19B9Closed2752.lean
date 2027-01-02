import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B10.result
def raw := trimStage Profile28B9.data 19 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++'/+'9P;$'8)O$$*)8#)*8#';$8P*'$$*#O$9#8P#$#9$$##(Q..&'&9$&;%&%O%$%8$(''$#'$8#&&%&%9(P$%g(#%8P#Q$(%((gOl''$)''$$(P'Q:#$$#(#*)*#*#9''$9((#$8#$#9O#((T#R((O;)8#))*8P9R*#**#A))*9P**##*iQ;V?&&%&8%%$Q%9$%8$O((#%&$#%((g%;((P$#%((gO(9hP#(i((l''$*'$8(P$R$8#$(#8**#<$:(R##(#T;((T?%;((P0S0%##(i%%(OiP9Q0l(#mUo&$(%$jP((##$i#:(O;h#(Q((g;VH%%((0(T8P#(gD(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B9
