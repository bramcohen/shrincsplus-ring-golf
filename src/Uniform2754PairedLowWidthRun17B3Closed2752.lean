import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B4.result
def raw := stage Profile17B7.data 17 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+O++O+P+//O/#/#/++O+#+#+U'Q'#'O8Z$#$..O.#.#.V&R&#&'+O+#'#'..O.#.#.&&O&#&#&_%8O%#%g++O+#+#+V''O'#'#'))O)#)#)''O'#'#']$#$8O$W(#(//O/#/#/V))O)#)#)#2O2#2#2//O/#/#/))O)#)#)V**O*#*#*V..O.#.#.V&&O&#&#&eU%#%#%8Z(#(++O+#+#+V''O'#'#'*)O)#*#*''O'#'#'$$O$#$#$''O'Q8O$#(#(U#&&O&#&#&V%%O%#%#%W&U%Z0#0(0O(i8O;..O.#.#.&Rg.n($O$#$#$&h&h&(h$#(#$k$O((i9n&&O&#&#&V0j0hR(#(%Ri(O(#9U("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 3 := by decide +kernel
theorem part5 : test raw offers 5 3 = true := P f5
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f2) f5) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
