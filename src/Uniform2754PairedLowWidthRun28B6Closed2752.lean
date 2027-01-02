import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 6 WidthRun28B7.result
def mask : Nat := (eval% MaskColumns.widthMask "5yqZaQFAd<&sfe`xSG9=P}cYV8bB>{ptn@6dO;l;vvL={zD1ieSy!y!~~$q7&z<HiXG}25E|l(JE7R;8dFRB+cv&{LK$mC~pHOM4nzH@QALNS~|_CCsHKJ|Ws%8j?~p=sCVY|V%<Q&xvC+47?3E#yUS!7l%D7_Pw+kbH;Oz(EO(n1rfx&*K3qP~:GR38o$~qiM5;WfXkv76*l#Q9cB5|!x8cl0`~pQX:8j0l$zh=d1Y|~QBaat}^<+nNISev+7m}5#+6*82*Qu")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B6
