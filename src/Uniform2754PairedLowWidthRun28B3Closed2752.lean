import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B4.result
def raw := trimStage Profile28B7.data 28 9 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/11O1#1#1++O+#+#+`''O'#'#'33O3#3#3V..O.#.#.++O+#+#+..O.#.#3U.V&&O&#&#&V++O+#+#1V'R'#+)/O/#/#/++O+#+#+''O'#'W'`/4O4#4#4V)/O/#/#/22O2#2#5//O/#/#4))O)#)#/)/O/#/P)O)#)#)V.3O3#.#3V&.O.#&#.S.O8T&&O&#&W&]%O+1O1#1#1V'+O+#'#+))O)#)#)++O+#+#1''O'#'#'U+$R$#'V..O.#.#.V&&O&#&#&_.%T&S%P%O%P%Vm3Vm.$'O'#'#'..O.#.g$j%g8Q&#.$v&l.V%l&S%O8Q&g%%O%i%l&(j0g(0O0#(O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem broadOK : wideTest 28 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B3
