import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 28 9 10 (memo (fastFinish 28))
def mask : Nat := eval% MaskColumns.decMask "++')':P>$*O$8)8#)*8#';$8O$*'$8#P9(R#$#$##$$##(#9&8'&9$P9%&%O%$%8g''$#'$8(&&%&8%%$P(%g((%:g(#O$(%((gO(8i''$*''$8P'R8(#$$((#**##*#9''$9($#$8#$#(#P(9#Q##(#9((O;)8#)*9P*R*)*#*#B))*:O**##*#9ZD&&%&8%%$P%Q:$%%(8%&$#%(8#%;0%(P(%(8#O((0(hP#(i0(l''$*'$9P$R8(#$((#8*#<$'$9((O$##(#9O(S((#E%;0$(T((0%((0(#8%O#(iP(0(Sk00#<x&$(%$$(iP(9g#(#:(#<i$i((#<VH%%(g((U#8((#<V00O(Qg"
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
