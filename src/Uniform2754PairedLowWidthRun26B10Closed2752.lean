import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 26 9 10 (memo (fastFinish 26))
def mask : Nat := (eval% MaskColumns.widthMask "1rY^Qga~1eA`K5S+7?eXQ&Z%+Jd:I3+Yx^B2I(}DcYn2`FS4aGrr(PV8VUfHEa%H#t=EOs5H)!DuVu*O_Fwb=51sx^}$:|gR8K}Ou)w>XoZ8$rBDy|aniCJ1NOW2h{:O{OMy8^I1>?B6cI%*Gy>IKaG=PAQ3NvYulCS_Pxpg")
def result := mkRes 26 mask raw
theorem ok : Ok 26 mask raw := ok_of 26 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B10
