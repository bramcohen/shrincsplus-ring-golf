import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 25 8 10 (memo (fastFinish 25))
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$#))*#)*8#';$8O$#'$$##P9(R#$#9$$##(Q&8'&&%&$P9O%O%$%8$(''$#'$$(#&&%;$P(%g(#%8$O(Q$(%((gO(k''$*'$8(P>(#O((#**##*#9$;((P(#$#9P9R##(#9((O;)8#)*8Q*Q8)*#*#B))*9P**#<`?&&%&8%%$P;$%8$O((#O$#%((gO:(8O$#%((gO(9hP#(i((l''$*'$8(P;($$(#$(#9*#<$8($((Q##(#9V((OD%;(8O0S0%g(i%QiP(0(Q0l((O;x&$(%$gO%P(P(%#g#:(O;h#(Q((g;VH%%(g(T0Q((g<U(("
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B10
