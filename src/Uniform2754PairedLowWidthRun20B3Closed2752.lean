import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B4.result
def raw := trimStage Profile28B7.data 20 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+]'#'8O'Z.3O3#.#3..O.P.S&O'+O+#+#+..O.#.#.&R&#&8O&a%#%++O+#+#+V''O'#'#'))O)#)#)++O+#'#+''O'P'V$R$#$8O$Q//O/#/#4V)R)#/#2O2#2#2//O/#/#/))O)#)#)V*R*#*8O*Q..O.#.#.V&&O&#&#&eZ%P%#%#%8T++O+#+#1V''O'#'#'*)O)#)#)'+O+#'#+$'O'#$#'8Q'O$$O$#$#$V&.O.#&#.&&O&Q%P%#%#%Q&P&8Q&O%%O%#%#%](#((0O(#9.j.gVi&h&$$O$#$#$m.$j$#$n($O(j(k(&&O&#&gU&%%O%h%0Um&(j(#(0T%#("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem broadOK : wideTest 20 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
