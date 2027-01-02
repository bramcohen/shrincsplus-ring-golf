import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B9.result
def raw := trimStage Profile17B9.data 16 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "J{@nwtLC}BvxI{*xcnz+t3Zf#taGHTfZF0=@^:oMb#peLL5V*R*#QO<*ZM17m`pwNdRpiF*T7s=<CA?^5UfFY&GOaR*2nV`Ax_^1mXo~l~q5OaxWpMam98}~V4B;SPKinan1(5rHbt<Xv}$>$jS8Uh8L@eO7Btk")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B8
