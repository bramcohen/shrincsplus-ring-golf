import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 7 8 2 WidthRun7B3.result
def mask : Nat := eval% MaskColumns.decMask "+#=VH+U?'U?'U._H&v&v%U'_H'v$v$U/_H)v)v*U&_H&v%v0U'_H'v$v(U%_H%v0v?|||z0|90"
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
