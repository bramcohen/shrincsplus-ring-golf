import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B4.result
def raw := trimStage Profile17B7.data 13 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#+#+8O+W'#'//O/#/#)++O+#+#''P'#'P']$'$O$#$##..O.#.#.V&&O&#&#&'+O'#'#'&&O&#&#&]%#%Q%P$%%Q(g++O+#+#+S'#'8O'P$))O)#)#)''O'#'#'S$#$8O$Y(Q(#9//O/#/#/V))O)#)#)#2O2#9)/O)#)#)*)Q*#*)U8O*#9V..O.#&#&8O&W%#%S&U%O%P%R%S(S(O0(O(i++O+#+#+'R'#'8O'#$#$**O*#*#*''O'#'#'$$O$#$#$V(P(#9(h;&&O&#&#&S%#%8O%#0#0S%#$U%S(#(00O(#9((OD&.O.oP$j$#$($O$#(##n((O(#9$$TH&&O&i%R%O(0O(#9((Ti0#(#("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
