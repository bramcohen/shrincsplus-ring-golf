import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 18 8 10 (memo (fastFinish 18))
def mask : Nat := (eval% MaskColumns.widthMask "F+;`?r(P4r+tJXp>b_^(t_AmakqH8o^qqJ@o6Y5<mtMp36gr1S(HNysU{4g4&rG@)5%)Qmm*I<?JD4~:B&nl{z!`wO7wOOGx&t>2FDh#=NV=!{CKT(^{JQgj&?1bEC3Ch>$Y%&7v&8")
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B10
