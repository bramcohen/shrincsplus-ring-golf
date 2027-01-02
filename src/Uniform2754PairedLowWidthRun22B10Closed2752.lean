import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 22 8 10 (memo (fastFinish 22))
def mask : Nat := (eval% MaskColumns.widthMask "31r;eM9j(2^pDP>+2+X(oS{ZdCC~<2uVBXztbc&FXd4SG;KyEay@Frp6JQ`}TLl9|jqpAMj6Jfs&?xkE:r0f~F?xbhihL6HkG~$$&l6cm4t@Ar<`QC~w!fG9rqjqUnN~tS!O2L2n*2*_X^;sRpA&zJU")
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
