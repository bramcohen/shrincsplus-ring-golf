import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 9 8 10 (memo (fastFinish 9))
def mask : Nat := eval% MaskColumns.decMask "'8)''$$#O$'$'(O$8*$$#8))*#*#9$;P'O#$#9$(#<$$T?&&%'%%(g&%:((#%%($0(h$8#$i%%($((S#(i0m(U?$8*$$R($(Q((#<**T$(#(UM@))*#**S8#9**l?**TMC%;#(P0%0(h00l%%O(Q00#(j0(|A$8#$(R(8#9((l?((TMC00#(#iPMMM$%(#(Q0(|MM#(("
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B10
