import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 7 WidthRun16B8.result
def mask : Nat := (eval% MaskColumns.widthMask "38By:3s;v}8@J6|J1V2P$`E:?:NBgdt$M2#9ZVK{XY(MeG1ObN{ik*)ORr?N7O7L)+T}:1!e43Ma>_^w9B}PTrIPYOfxNS)TqDW?(o<X*g5F!30B`wpR!X#95_ob2(WeLgFiM<pi`!y:Y0T:FIY;i~C")
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (K mask raw 0 1) (K mask raw 1 3)) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
