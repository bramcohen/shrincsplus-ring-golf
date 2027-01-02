import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 16 8 10 (memo (fastFinish 16))
def mask : Nat := (eval% MaskColumns.widthMask "UAo3BEp:Y%e2+Qe{M=o05kVk%qb@o0r_1+bcY_z71wdA1>0DgSX0%%Xu#x~X@d0<+4@nsO=b`k`3_9<OtY&3;zY5%Hs_@Q{?vHiY{L64lrs_H$5h9DvXj!ko0")
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
