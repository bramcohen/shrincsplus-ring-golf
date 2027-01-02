import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 3 WidthRun8B4.result
def mask : Nat := eval% MaskColumns.decMask "++##+#+#+U'8O'#'#$)/O)#)#)+'O'#'#$'R$S$P#'$Q(O$P;..O.#&#&Q&O2%&&Q%#%''O'#'#$&&O&#%*0Q%O#(%%Q(gQg90(l++O'#'#'8S$$P$#$#())O)#*##''O$#$#($$Q(##Q(#9$(T?//O/#)#)T2*))O)#*#*#>))O)#**#**O*#9VH&&O&#&2%S%*0%%O%O#(]0(#S(g00O(i((u''O'#'2$S$*($$O$Og**O*#9$$O$#(g((O(#9$UH&&O%#%*0%%Q0(600O(#90%O0R0TiMr&n*g#($l#(O;%%O(QMC%%O%#0(#00O0"
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B3
