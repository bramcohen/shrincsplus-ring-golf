import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 19 8 10 (memo (fastFinish 19))
def mask : Nat := eval% MaskColumns.decMask "++')''$'$';R$*$9#))*#)**##''$'$'$$Q#$8##$;#8'O#$#9$$#<&8'&&%%$O%&R%O$%%(g''$#$8(#&&%9($(P(%((g%%($((hP#(i((l''$*$9Q9($($$(#$(#8**##*#9$$($8S#(#Q(#<V?))*#)*8Q*R**##*#B))*8Q**#<VH&&%;(S0O%%((%$#(#P#%((gO0%8#(P(#(i00#(j%(l(m''$*$8(Q9(O$$(#$#B$$(($(P((#<VH%%0%8(gQ00#O00##(i(U0O(#:nMk$(%((Q(($(#8((l?%(O(QMt(#((P00#O#K("
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
