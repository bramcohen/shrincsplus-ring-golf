import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B7.result
def raw := trimStage Profile17B7.data 11 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "5Oas`S6`0T:}j+X%ok#1bx(VMK!eZ:tsH?)msISBa?GQaJe?PMz?2FQ+WQsl?uD5;260d{^?77WtnbdbW+SW|3Z<m8?_R_koK*zgSqMLEF)pYK+)5ctrkisAH%c)IY&W}uebH13%9I=gc%#S~z&1WrB>^XjOJ>FOAhu*VTw3))%(zTwQe^enVWXEET`LGz%qN")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
