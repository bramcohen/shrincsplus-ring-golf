import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 12 8 6 WidthRun12B7.result
def mask : Nat := (eval% MaskColumns.widthMask "31r^?S~5er+<Hm>AE(RLhpCeFH$e{rXIXxf!%7#jR(Ve%t~k1L3y6E~(*V{dyV*l$91`#G9aF6QWrFR0N^%DQj|hV_6?OinF8p>S)4z{khZWj#q}kFqi?t6+M(>7LVoKecc:vJdKZ|NT@oJ2A2D{Vh{")
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B6
