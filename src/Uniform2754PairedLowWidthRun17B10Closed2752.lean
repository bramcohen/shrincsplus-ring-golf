import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B9.data 17 8 10 (memo (fastFinish 17))
def mask : Nat := eval% MaskColumns.decMask "+'')''$'$';R$*$9#))*#)**##''$'$9Q#O(##$$($$(#Q$#$#Q(#<&8'&&%%$O%&R%8$%$(g''$#$Og&%:((#%%$(%(hO(9hP#(i(m''$*$$($Q9P$$(#((#8**##*#9$$($($S#(#9((#<$U?))*#)**R*R**##*#B)**#*Q**#<VH&&%90%(%;0$P((0(hP#$S0%0S(#(i0(lV?''$*$8(Q9(O$$(#(#B$$(8Q((#<VH%%0%0%#gO(00(#8(0#<((T00TnMk(#%(S9i(l?((TMC0%O(R0"
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
