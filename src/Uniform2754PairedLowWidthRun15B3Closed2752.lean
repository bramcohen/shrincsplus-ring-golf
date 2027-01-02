import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 3 WidthRun15B4.result
def mask : Nat := (eval% MaskColumns.widthMask "T0;|wlRWS{nRhFp`P?V~a$Bs*bAf0O_e2S#i|?O&HTNdv`aCzB:espqlY(2hUZ{dYA^Kxnqj0c:#K38P?YbqjR:QE~3^`J)*Aybf!=DL|pcX`Ri=<*?fy@nae4>Nje*lRBpii{~*4|8PRlRMDqr9*%pNo*6wOI(gZBT@0Wiurc~%ilAYIhb1M0#iOJ9")
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
