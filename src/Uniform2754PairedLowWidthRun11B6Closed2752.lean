import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 6 WidthRun11B7.result
def mask : Nat := (eval% MaskColumns.widthMask "5Oas`S6`0T:}j+X%ok#1bx(VMK!eZ:tsH?)msISBa?GQaJe?PMz?2FQ+WQsl?uD5;260d{^?77WtnbdbW+SW|3Z<m8?_R_koK*zgSqMLEF)pYK+)5ctrkisAH%c)IY&W}uebH13%9I=gc%#S~z&1WrB>^XjOJ>FOAhu*VTw3))%(zTwQe^enVWXEET`LGz%qN")
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
