import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 26)
def raw := trimStage Profile28B9.data 26 9 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$*))*#)*8#';$8O$*'$$*#P9(#Q#$#9$$##(Q&8'&&%&$P9O%O%$%8$(''$#'$$((&&%&%9$P(%g((%:g(#O$(%((gO(k''$*'$8(P$Q9(#$$((#**##*#9$;((P(#$#9P9R##(#9((O;)8#)*8Q*Q8)*#*#B))*:O**##*iQ;V?&&%&8%%$P;$%8$O((#O$#%(R:0((O$#%((gO(9hP#(i((l''$*'$8(P$R$$(#$((#8*#<$:((Q##(#9V((OD%;0((S(80%g0(#8%P(iP(0(Rl((O;x&$(%$((O8O(P(%##(#:(O;i8P((g;VH%%(g(T0Q((g<U00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem broadOK : wideTest 26 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B10
