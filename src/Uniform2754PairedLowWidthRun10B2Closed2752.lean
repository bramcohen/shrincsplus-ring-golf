import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B3.result
def raw := trimStage Profile17B7.data 10 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask ":8?Q>L?Uj)XlL9}uyd$2@P^oH)=>ee_t<*l9)(PE26>UL58@6ur=x)v(;W9:H9(BG&X8HvndvF6^(&4;LcF4bBtJaj5aGg8qeFn2(+NapC0iVm^")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem broadOK : wideTest 10 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B2
