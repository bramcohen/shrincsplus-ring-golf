import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B7.result
def raw := trimStage Profile28B7.data 28 9 6 source
def mask : Nat := (eval% MaskColumns.widthMask "5yqZaQFAd<&sfe`xSG9=P}cYV8bB>{ptn@6dO;l;vvL={zD1ieSy!y!~~$q7&z<HiXG}25E|l(JE7R;8dFRB+cv&{LK$mC~pHOM4nzH@QALNS~|_CCsHKJ|Ws%8j?~p=sCVY|V%<Q&xvC+47?3E#yUS!7l%D7_Pw+kbH;Oz(EO(n1rfx&*K3qP~-GR38o$~qiM5;WfXkv76*l#Q9cB5|!x8cl0`~pQX-8j0l$zh=d1Y|~QBaat}^<+nNISev+7m}5#+6*82*Qu")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 fits7)))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B6
