import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 14 8 9 WidthRun14B10.result
def mask : Nat := (eval% MaskColumns.widthMask "4t_#F`?J8eUB?=ebS8)tb$8K6_)`EXvx+2w#4%BNFkW8Lg$XlX6tdBjm5ZKQ;cnk=Vz#MI72%mNZ*vBF>YRCd;Ehn<&kRCQCU3|aZYQ8ndAy&^RHe")
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
