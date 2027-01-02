import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 3 WidthRun27B4.result
def mask : Nat := (eval% MaskColumns.widthMask "3|d4%}}M?b*S@:dXI~I:Lmn*Dyj7c#Dh:1K;@ZB}6Y$(k1I01X:V60Xz}^:::%&6h44+Y!&&V(3ES1T>0E!eN$X$txWXsa2!Bp%A7&?>R;KzFc8l47&VAr;3H2r!(zLuA=2R@=i25gRwq=`?s~ISt3!5pE;;Lv&dofZ`@")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B3
