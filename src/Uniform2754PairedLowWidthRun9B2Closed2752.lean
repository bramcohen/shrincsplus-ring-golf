import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 2 WidthRun9B3.result
def mask : Nat := (eval% MaskColumns.widthMask "!(!=^&0PxCMM#~qqM?FhOFEKkDqQe(}2+!k+:cS#g=FhE(H(oNP4wP@%EE48R>6q+R3F$11o{Uan+8TA+w)*1mUm3W;uqttB~@qUKF^@`1=Wb)h")
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
