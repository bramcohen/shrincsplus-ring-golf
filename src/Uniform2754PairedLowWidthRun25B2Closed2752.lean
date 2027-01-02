import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 2 WidthRun25B3.result
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4Y3zPMdgi`md2R<<tTRu%!qwN>kMHku!PueY6xZIb~M~Ou0bB#57@RJ=Ya9DJKVsb:uX!scog|g:$zWPiw6dI0>UrO{bosLGiuw>y")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B2
