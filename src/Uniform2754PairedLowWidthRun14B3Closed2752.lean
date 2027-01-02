import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B4.result
def raw := trimStage Profile17B7.data 14 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#+#++P+R+Q'#'//O/#/#/++O+#+#+S'#'8O'Y$Q$#$O..O.#.#.V&&O&#&#&'+O+#'#'..O&#&#&8Z%#%U$%%O%h(++O+#+#+S'O''O'P'))O)#)#)''O'#'#'S$#$Q$Q8S(Q(#9//O/#/#/V))O)#)#)#2O2#9//O/#)#)*)O)#*#*)U8O*P#S9..O.#.#.&P&#&#&8Q%#%S&#&]%#%8O%W(#(00O(i++O+#+#+S'O''O'P'*)O*#*#*''O'#'#'$$O$#$#$V(P(#9((T&&O&#&#&S%O%%O%P%e#(#(00O0#9((l?&.O.h.kO&$l$($O$#(#(n($O(h#%%O$P(#G&&O&h&S%O(0O0#(#(Q(P#kO$#("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem broadOK : wideTest 14 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
