import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B4.result
def raw := trimStage Profile28B7.data 25 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/+1O1#+#1++O+P+V'R'P'O'P'33O3#3#3.V.O.#.#.++O+#+#+..O.#.#.]&O&&O&P&V++O+#+#1U+'R'O)/O/#)#/++O+#+#+''O'#'#'`$R$#$/4O4#4#4S/O)/O/P/22O2#2#2//O/#/#/))O)#)#))/O/P/))O)P)V..O3#.#3Q.Q&&O&#&#.&.O.Q8Q.O&&O&#&#&`%%O%#%#%+1O1#1#1S+O''O'#'#+*)O)#)#)++O+#+#1''O'#'#'V$P$#$P$S$..O.#.#.V&&O&#&#&_.%R%#&%%O%Y%S0Om3n%l.$'O'#$#'&.O.#.g$%O%j&O&Q$j$#$V&l.&&O&#&o&%%O%#%O8O&#&O%l%U&(0O(#(g((Q8("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem broadOK : wideTest 25 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
