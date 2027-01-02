import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 26 9 10 (memo (fastFinish 26))
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$*))*#)*8#';$8O$*'$$*#P9(#Q#$#9$$##(Q&8'&&%&$P9O%O%$%8$(''$#'$$((&&%&%9$P(%g((%:g(#O$(%((gO(k''$*'$8(P$Q9(#$$((#**##*#9$;((P(#$#9P9R##(#9((O;)8#)*8Q*Q8)*#*#B))*:O**##*iQ;V?&&%&8%%$P;$%8$O((#O$#%(R:0((O$#%((gO(9hP#(i((l''$*'$8(P$R$$(#$((#8*#<$:((Q##(#9V((OD%;0((S(80%g0(#8%P(iP(0(Rl((O;x&$(%$((O8O(P(%##(#:(O;i8P((g;VH%%(g(T0Q((g<U00"
def result := mkRes 26 mask raw
theorem ok : Ok 26 mask raw := ok_of 26 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B10
