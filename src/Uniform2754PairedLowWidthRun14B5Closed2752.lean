import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 5 WidthRun14B6.result
def mask : Nat := (eval% MaskColumns.widthMask "9T^ee*zO8Knt(0PLG+NZ>l!Dp`r:bbN}Z?9gz)Et0~hZyh3*^OL>4)BT6^WB3IdTD(rVZ}e<)Vk;AbYKE&*sJXylV~eLdyx}BJ@N4|ln}<nR}_GB&07#4:=W>pr#m)tH81dgtfEoym<1h|joc0nWb9(x{oR|vWue*SKE5OkHd")
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
