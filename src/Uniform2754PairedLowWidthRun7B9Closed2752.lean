import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 7 8 9 WidthRun7B10.result
def mask : Nat := eval% MaskColumns.decMask "'8)''$$#O$'$'(R*$$#8))*#*#9'$:S#$#9$(#<$$T?&&%'%&(g&%:((#%%($(i$8#$i%%($((S#(i0#=((u'$$*$$P$;R#<**T$(#(UM@))*#**S9P**l?**TMC%;#(P0%0(h00l%%O(Q0(#(jPM@$8#$(R(8#9((l?(gMI%0#(#i0(#MMM%%(#(Q|MM9("
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B9
