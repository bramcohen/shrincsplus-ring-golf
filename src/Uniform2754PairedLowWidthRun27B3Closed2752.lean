import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B4.result
def raw := trimStage Profile28B7.data 27 9 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/+1O1#+#1++O+P+`''O'#'#'33O3#3#3V..O.#.#.++O+#+#+..O.#.#.`&&O&#&#&V++O+#+#1V'R'#+)/O/#)#/++O+#+#+''O'#'#'e#$O/4O4#4#4V)/O/#/#/22O2#2#2//O/#/#/))O)#)#))/O/P/))O)P)V.3O3#.#3..T&P.#&#.V8Q.O&&O&#&#&`%R%O+1O1#1#1V''O'#'#+*)O)#)#)++O+#+#1''O'#'#'V$R$X..O.#.#.V&&O&#&#&_.%T&S%P%O%P%Vm3Vm.$'O'#$#'..O.#.g$%i%g8Q&#.$s$O&l.V%l&S%O8Q&g%h%i%jP(j(g(0O(P$"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B3
