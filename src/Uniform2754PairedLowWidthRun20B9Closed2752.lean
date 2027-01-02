import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B10.result
def raw := trimStage Profile28B9.data 20 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "J{@nwtLC}BvqD}|@QD^kkq?c!kxt#nf)telC>X0&y{ooGBx2+6NUM^(|Px6_?@}*k?&myHYK)_L+1%sZepEk:@%}Ig=;)FgvXcBtthO~bl}cm%F6k6acg!EeAQbm7Gl:IYX7kEr=LuMHfB=};M9Z:xSh7`|)gfG")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem broadOK : wideTest 20 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
