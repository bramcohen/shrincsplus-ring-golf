import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 8 8 10 (memo (fastFinish 8))
def mask : Nat := (eval% MaskColumns.widthMask "WOm)D1Uga|dj7bWr;$afhjKZN!|hjnp7A+QSg`~a$Co1P&e>BeqQRYgOiDY0EnpMbChqK:37h8l>>?nPbl}iqT_0r95:kQ_kSDsvOzl#Cg>L@F;<%=)Va0?#_6R(wQmc")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B10
