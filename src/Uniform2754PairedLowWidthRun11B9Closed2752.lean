import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 11 8 9 WidthRun11B10.result
def mask : Nat := eval% MaskColumns.decMask "++')''$'$';$8O$*$$($#))*#)**##''$'$$($Q#$*#8$$($(#S#S#=&8'&&%$$O%&%O%(%8$%g(#''$#$Og%:$#(Ph(h%0#(#:%%l(m''$*$$($Q9P$$(#((#8**#<$$($((R##(#9((O;V?)8#)**Q**R*8#*#B)**#*Q**g;*#M8&&%9($#%;((P(9hP#(iP9S#(i(m((u''$*$$((O$:#8$$##(#B$$(#(Q((#<nH%%($0(Q0#(8P((g;W#^Ml#$jP(#q?((TMC00T(("
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B9
