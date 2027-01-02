import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 2 WidthRun10B3.result
def mask : Nat := (eval% MaskColumns.widthMask ":8?Q>L?Uj)XlL9}uyd$2@P^oH)=>ee_t<*l9)(PE26>UL58@6ur=x)v(;W9:H9(BG&X8HvndvF6^(&4;LcF4bBtJaj5aGg8qeFn2(+NapC0iVm^")
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B2
