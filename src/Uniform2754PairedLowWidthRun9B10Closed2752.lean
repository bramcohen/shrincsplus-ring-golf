import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 9 8 10 (memo (fastFinish 9))
def mask : Nat := (eval% MaskColumns.widthMask "4=TJ0^BU#~Hf$|03zJ&D0GAKp4`#H`vn&g(my{955IkwhIkr?j!+Mz~K!936$9BnPaEaXXcXRyy2CM>}r3^xf$@>#5ohn#C_WS~D;39}`<`d*69Q=+M3#9@2")
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B10
