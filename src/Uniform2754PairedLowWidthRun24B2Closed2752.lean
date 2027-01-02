import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 2 WidthRun24B3.result
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4Y3zPMdgi`md2R<<tTRu%!qwN>kMHku!PueY6xZIb~M~Ou0a)?nlqJ&es)edhxAK#4))EVb^L#AbhZuodHDnkq5!?p`m@abtGZ)H)")
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
