import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B4.result
def raw := trimStage Profile28B7.data 21 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+`'P'#'#'8T.3O3#.#3..O.Y.++O+#+#+..O.#.#.&R&#&8O&a%#%++O+#+#+V''O'#'#'))O)#)#)++O+#'#+''O'P']$#$8O$Q/4O4#/#4//O/Q)R)#/22O2#2#2//O/#/#/))O)#)#)V*R*#*Q*Q..O.#.#.V&&O&#&#&W.S.&&S&V%R%#%8O%Q++O1#+#1Q+Q''O'#'#'*)O)#)#)'+O+#'#+$'O'#$#'8Q'O$$O$#$#$V..O.#.#.&R&O%&O&#%#&V8Q&O%%O%#%#%]0g00O0#(#(nVn$$O$#$#$m.$l$n($O$#(g((O(i&&O&#&gV%%O%iU%m&(j(m0g#(O("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
