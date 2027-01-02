import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 18 8 10 (memo (fastFinish 18))
def mask : Nat := eval% MaskColumns.decMask "++')''$'$';R$*$9#))*#)**##''$'$9Q#P##$$($8#Q$#$#Q(#<&8'&&%%$O%&R%O$%%(g''$#$8(#&%:(gO$(%((g%%g((hP#(i(m''$*$$($Q9P$$(#$(#8**##*#9$$($8S#(#9((#<$U?))*#)**R*R**##*#B)*9Q**#<VH&&%;(&%:0O%%((0(#(#P#%O8O0%0$#(P(#(i00#(j0(l(m''$*$8(Q9(O$$(#$#B$$(($Q((#<VH%%0%8#gP8(#800#<(P(Q0O(#rMk$#%((Q(($i((l?((TMt(#(Q00"
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B10
