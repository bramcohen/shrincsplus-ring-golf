import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B4.result
def raw := trimStage Profile17B7.data 9 8 3 source
def mask : Nat := eval% MaskColumns.decMask "++##+#+#+V'P'#'#'//O/#)#)++O'#'#'8S$S$##Q$Q$$O(#9..O.#.#&S&O8O&#%#%''O'#'#$&&O&#%#%U$%%O%#0#(S(g%(l++O+#'#'8O'U$#$#$))O)#*#*''O'#$#$8O$P#S9Q(Q(#=//O/#/#/S)#)8O)P*#2O;))O)#)#*8O*#*gS:PD&&O&#&#&U%8O%#%#(%&S$%%S0S(g%0O0i0(O(r'+O'#'#'8R2$8O$#$#$**O*#9''O$#$*(($O(#9$UH&&O&#%#%8O%O*08O0#9%%O%#(P0O0#9((lMsPj(%O$#(g#(O(#9%%O%#(O?(|9%%O%g*0S((#H(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem broadOK : wideTest 9 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
