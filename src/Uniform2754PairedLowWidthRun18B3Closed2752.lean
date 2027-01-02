import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 18 8 3 WidthRun18B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+]'#'8O'Y$.3O3#.#.8O.Q&R&#&'+O+#+#+..O.#.#.&&O&#&#&`%P%#%#%++O+#+#+V''O'#'#'))O)#)#)'+O'#'#'8^$P$#$#$8S(//O/#/#/V)P)#)#)#2O2#2#2//O/#/#/))O)#)#)V**O*#*#*V..O.#.#.V&&O&#&#&eW%#%8O%W0#(++O+#+#+V''O'#'#'*)O)#)#)''O'#'#'$R$#$'T'$$O$P$S(g&.O.#&#.&&O&P&%%O%#%#%%&O&Q&T&%%O%P%S0O0P0#(#(8O(#9.j.gV%&l$$O$#$#$k&g$j$#$k%O((O(#9V&&O&#&#&V%%l(R0g%j%g(0O(#(#(0U"
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
