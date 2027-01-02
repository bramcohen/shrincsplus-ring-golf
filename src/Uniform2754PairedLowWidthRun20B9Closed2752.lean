import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 20 8 9 WidthRun20B10.result
def mask : Nat := (eval% MaskColumns.widthMask "J{@nwtLC}BvqD}|@QD^kkq?c!kxt#nf)telC>X0&y{ooGBx2+6NUM^(|Px6_?@}*k?&myHYK)_L+1%sZepEk:@%}Ig=;)FgvXcBtthO~bl}cm%F6k6acg!EeAQbm7Gl:IYX7kEr=LuMHfB=};M9Z:xSh7`|)gfG")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
