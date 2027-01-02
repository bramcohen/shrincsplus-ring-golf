import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 7 8 2 WidthRun7B3.result
def mask : Nat := (eval% MaskColumns.widthMask "1{n3r}Vu&)xYiacPu<<Nr+($jIZ_t=Z#n0P2A`y^J2q0rd5g8S7HMns|8)Y^GMMCx~vy*y@Ho35E7TRnqHVb`0REQCxK?Otdw!lFK0LSCCZYB")
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
