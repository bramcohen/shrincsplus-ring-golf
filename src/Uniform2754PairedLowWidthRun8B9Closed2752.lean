import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 8 8 9 WidthRun8B10.result
def mask : Nat := (eval% MaskColumns.widthMask "Gmd&:kL*Rb&qXYpKMd|gXNKnf4^pPjk0GAho1@kNkTza6M@>`eSOX)m0C$gw+G1&$O((HEbKCz4nAcFzi|ge&02z+SiYv&(Ylbwtx>zoZot*+$z<L?<7(AM(kAJQ?V2SFZQP~O)0r`G*g*TV0")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B9
