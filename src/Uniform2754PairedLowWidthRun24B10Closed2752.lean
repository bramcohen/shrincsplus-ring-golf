import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 24 8 10 (memo (fastFinish 24))
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$#))*#)*8#';$8O$#'$$##'$:#P'$#$#9$$##(Q&8'&&%&$P9%8O%$%8$(''$#'$$(#&&%;(P(%g(#%%0$O(Q$(%((gO(k''$*$9(P;($$(#O((#**##*#9$;((P(#$#9O#((T#R((O;))*#)*8P)*Q8)*#*#B))*9P**#<W#F&&%;$V%%0$O((#O$#%((gO:(8O(#%((gP9hP#(i((l''$*'$8(P:(($$(#$(#9*#<$8($((Q##(#9V((OD%;(8O0R#0%##(i%%(OiP(0(P00l((O;x&$(%$gO%P((##(i#:(O;h#(Q((g;VH%%(g(T8P#(g<U(("
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
