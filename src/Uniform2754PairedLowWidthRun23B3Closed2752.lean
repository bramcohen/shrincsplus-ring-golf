import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B4.result
def raw := trimStage Profile28B7.data 23 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+`'R'#'8O'Q33O3#3#3.R.P.O.P.++O+#+#+..O.#.#.&R&S&P&8^++O+#+#+V''O'#'#')/O/#)#)++O+#+#+''O'#'#'`$$O$#$#$/4O4#/#4V)/O/P/22O2#2#2//O/#/#/))O)#)#)e#*O..O.#.#3V&&O&#&#&W.O.P.&&O&P&]%O%%O%P%+1O1#+#1++T''O'#'#'*)O)#)#)++O+#+#+$'O'#'#'8T$$O$#$#$V..O.#.#.&U%&O&#%#&S&O8T%P%#%#%8^0P0#(#(nVk&g$$O$#$#'&.O.h.$%m&S&(h$#(#$8T&j&g&&O&Qk%g%%O%P%&&O&h&0nTg(O(#8(#("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem broadOK : wideTest 23 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 2 := by decide +kernel
theorem part6 : test raw offers 6 2 = true := P f6
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f2) f4) f6) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B3
