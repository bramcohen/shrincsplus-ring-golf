import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 27 9 9 WidthRun27B10.result
def mask : Nat := (eval% MaskColumns.widthMask "2L:zui8}xj*5GyxsbwRWly7IU+&>3oZYn`}$s^D!H<Y5>d4Eq3vZz{*9<:DpdO4%~m2J$hP6hWdTVx<C>uGM4YiLA%0oWRVP6O})?#B147$5QlyhV)Y`$33JRjl4i:un4;J3N13i*Qkbh*IcO2:#<v:_bLACv##1^T1kMwE?QUo^@tjGzeyKXDt2b$Q;sIN5KJnz")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B9
