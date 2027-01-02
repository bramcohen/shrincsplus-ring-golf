import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 27 9 10 (memo (fastFinish 27))
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$*))*#)*8#';$8O$*'$$*#P9((Q#$#(##$$##(#9&8'&&%&$P9O%O%$%8$(''$#'$8(&&%&&%8$P(%g((%:iO$(%(hO(8i''$*'$8(P'8O9(#$$((#**##*#9$;($P(#$#9P9R##(#9((O;)8#)*8Q*Q8)*#*#B))*:O**##*iZD&&%&8%%$P?$O(8O$#%(8#O:0$(P(%((gO((0(hP#(i0(l''$*'$8(P$Q9(#$((#8*#<$;(Q##(#9V((OD%;0((V0%((0(#8%O#(iP(0(Rl0(O;x&$(%$(jS(%##(#:(O;i8P((g;VH%%(g((S0(#8((g;V00O("
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
