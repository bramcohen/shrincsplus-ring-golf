import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 2 WidthRun9B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=+UH+U?+U?'U._H.v&v&U+U'|9'v'v$U/_H)v)v)U.U&|9&v&v%U'_H'v$v$U&_H%v%v0|||A(U%_H0v("
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
