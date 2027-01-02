import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 3 WidthRun24B4.result
def mask : Nat := (eval% MaskColumns.widthMask "NHv}xtO2s|}D8tqIa!>uK^jQrjEB`BSu{XdOIOQ`zN%@XK`*:)>QNFC^il}^k~)N0HteoDnNuN92H~h9%9b3!AMzFqR!X{54?QH7BCElh_JMrm4U5Vu`T!yzXg&8WQ#1yna:P#pzy2k9B:_^Gff7m87?Do6mMER2@(K4:WJJz5Kw|+{uJXJ+0GM`s~_eI!")
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
