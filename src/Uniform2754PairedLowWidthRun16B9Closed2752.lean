import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 16 8 9 WidthRun16B10.result
def mask : Nat := (eval% MaskColumns.widthMask "5>6|!Mj#I_wEP(8vt1ycyzo7:oDw(~0W4YbET_3^*qLEt?:wCkZ<o&@VYSFOZzLTBF7;XV@ntuuky6GRrgMTPGHQv4qW6rgcd2)WGJ0$}PB|*g#^~<N4l@Wy|P&3KCXHZ&7ZiY")
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B9
