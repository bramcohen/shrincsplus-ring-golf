import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 24)
def raw := trimStage Profile28B9.data 24 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "31v$MLg|p#h?aa`1W+5%5${pQPH$6(n@P%p#1avO%i`bL*mLkLgpth5q`{%us+<(>OFlSCQtJaM~w@t8-S+VX|l(uPLfqlC+)nF`NpG$1G^4NjaE_f5b?P!d6atcR!7VHiE%IJEtn|!Sp&rpxc^&p$=")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits2)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
