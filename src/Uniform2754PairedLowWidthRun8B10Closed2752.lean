import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 8 8 10 (memo (fastFinish 8))
def mask : Nat := eval% MaskColumns.decMask "'8)''$$#O$'$$(O$8*O#8))*#*#9$9($R(#(#Q(#<V?&&%'%%(g%;((P(9h$$(#$i%%(g(Sk(#=(v$$(*$$S$(Q((#<**T((#(UM@))*#**Q*9#9**l?**TMC%%0%0%#(S(h00l%U0(#(R(OM@$8#$(R(8#9((l?(gMI00#(S(#MMM$%O(Q(|MM8("
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B10
