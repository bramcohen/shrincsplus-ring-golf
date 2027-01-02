import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 26 9 8 WidthRun26B9.result
def mask : Nat := (eval% MaskColumns.widthMask "pZ*}0TGQx}(}L*wLh(F0UVgN!|gk8i2V2Z+9L9IQ66n%ck7HvWj@D?hR+V0kKw+zUGT*B8bH?b%&<F0Bi%!:bQpkfwUW5RT?N6Z*Q`6M9Mm3H_HeQM;FCJ_}+@V5&RCI25omz1*Py5||hC%sa`&R9J_*aTB{3N4xJ;~")
def result := mkRes 26 mask raw
theorem ok : Ok 26 mask raw := ok_of 26 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
