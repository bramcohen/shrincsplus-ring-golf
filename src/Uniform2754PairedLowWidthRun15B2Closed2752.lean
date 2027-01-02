import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 2 WidthRun15B3.result
def mask : Nat := (eval% MaskColumns.widthMask "UT>FU4)%H$vN$^e<@V*>Ey&DmM~54YE65Kc=ye(C6zAH+vAunHZ{LZME9N0_*a$5@W7pF{R2lBme5#=E#VF|30Z<k4lhS=sIr_R6}DB2t<D:16i=_0")
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B2
