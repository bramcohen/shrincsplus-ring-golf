import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 2 WidthRun14B3.result
def mask : Nat := (eval% MaskColumns.widthMask "UT>FU4=&8w!G$<sqZ9NuI?krKU}oJ0iP8ulKdo+2H994n;VcEk<R<sF8R?5YJOtQX{2b2O~$GvqKI~&FT;>bi$:+@9H`dtpM{W3kBj#k6ep%qlDprY")
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B2
