import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 24)
def raw := trimStage Profile28B9.data 24 8 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$#))*#)*8#';$8O$#'$$##'$:#P'$#$#9$$##(Q&8'&&%&$P9%8O%$%8$(''$#'$$(#&&%;(P(%g(#%%0$O(Q$(%((gO(k''$*$9(P;($$(#O((#**##*#9$;((P(#$#9O#((T#R((O;))*#)*8P)*Q8)*#*#B))*9P**#<W#F&&%;$V%%0$O((#O$#%((gO:(8O(#%((gP9hP#(i((l''$*'$8(P:(($$(#$(#9*#<$8($((Q##(#9V((OD%;(8O0R#0%##(i%%(OiP(0(P00l((O;x&$(%$gO%P((##(i#:(O;h#(Q((g;VH%%(g(T8P#(g<U(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem broadOK : wideTest 24 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 7 := by decide +kernel
theorem part2 : test raw offers 2 7 = true := P f2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
