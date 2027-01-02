import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B3Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 2 WidthRun17B3.result
def mask : Nat := (eval% MaskColumns.widthMask "S9NSGNX4AjB%e;1=ObCIBt%N|pUi{_ARN6(MidA?s!Q50hEnN{IVUxgf*sG^y&N~;l::rSVRGcCx@!g:51mP@l?rUHJq7)LN:Xx3jMWDYZ(OUWA?V}")
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B2
