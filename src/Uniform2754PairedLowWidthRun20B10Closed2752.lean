import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 20 8 10 (memo (fastFinish 20))
def mask : Nat := eval% MaskColumns.decMask "++')'9$';$Q$*'$8#))*#)**##''$'8$$Q#$8##$;#8'O#$#9$$#<&8'&&%%$P9P%&%$%%($(''$#$8(#&&%9($(P(%(8#%%($((hPk%(l''$*$9Q;($$(#$(#8**##*#9$$($8#(Q#$#9$(#<$$T?))*#)*8Q*R*8#*#B))*8Q**#<VH&&%;(S0O%%((%$((#O$#%((gO0%8((P(#%(h00#((i%O#R(m''$*$8(Q:O$$(#$#B$$(($(P((#<W#F%%0%8(gQ00#O00##(i0%U0#(8qMk$(%((Q(P#8($l?%$O(QMt(9P00##(#K(("
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B10
