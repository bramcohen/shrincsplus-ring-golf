import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 7 8 4 WidthRun7B5.result
def mask : Nat := eval% MaskColumns.decMask "++'/+'8$P9$$#+'')'$P//)#)**##''$'$$(R*'#Q$($(#9P#$Q$(#<..&'&&%%(&;%gO%$%$((#''$#'$$g&&%8$#Q$(%#9%%#(#Sg(Q0#='8)''$$P$'$$((O$$*$(#8))*#*#9'$($((P$O#$i$(#<V?//)2)*8O)9O##))*#*#92#=))*8Q**#<W#F&&%&%8$Q9((#%%($%(h&%$#%i%%(%((S#(i0#=0(u''$*'$$(Q9(##$$(#$#9**#<$$(8R(#<(mV?%%0%%(R(00Q00#<%%T0(^M:&%$(m8#Qm((uMC%%O(Q00"
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
