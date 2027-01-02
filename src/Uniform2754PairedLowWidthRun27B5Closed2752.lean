import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 5 WidthRun27B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P?/O'+'/82/8))+A)P''O'+8'R'+'T;.3.+.E&'O&8+8)+'9.;&8O&'.&S<V=%%+8/++'8P9P'+')':)/)#)8**++'<P*P$$';$R$'$R$S/82/8))P:)/8)#/)928#2#9//))/)<#)8**P:R*)*9O*S.;&8O&S&O<.O$U=V;%8P%&%R%R$+8)+'9O''R'O*'8$'))*#)*9++'?*'$9P$T$W9(#..&<V8%%&%9P$U&8S%&%?0%$&&%$O%((%:(9h'.mRh$h$8'$#$8(#&.&%&%k#%$$($P8Q%%$#%((##O(($(#8&E%i%g0($%O#%(9&Ok%O(%(9%%(0O#Rg#9O##("
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B5
