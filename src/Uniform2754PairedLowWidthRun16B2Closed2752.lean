import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 2 WidthRun16B3.result
def mask : Nat := (eval% MaskColumns.widthMask "S9NSGNX4AjB%e;1=ObCIBt%N|pv@vd2min^Y*%1fP(#MsU3dq4Kb~dUs)FgjE{enggvPGi%B$FcNPK)Z^|u;RI(*squMA>nEQ}tg}ios`mV{N2a0o(")
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B2
