import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 3 WidthRun19B4.result
def mask : Nat := (eval% MaskColumns.widthMask "T)(HY>b+^EZot$+S@u`$)8TP)1$<J;Q+P4fEQc6=Mf+=ZU8S|}eTe|OVJVAjgh5*t(Q`{nQdhDuWeJ%!+EFmB>ZwjN#e&Jg^Eja+9Eu(bFQ3UI9Gbi>1+^cf}I9x$}WF|N#WT**ID3otU`t4Cmi$sg#U8Z}*n@MvTNYfK#mO75BF(teRTx9a>n(yNg<")
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 3)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
