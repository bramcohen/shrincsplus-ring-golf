import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B5.result
def raw := trimStage Profile28B7.data 18 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "JdB@cOjQobNC^:ev:t~Yrw%o_F@qSF@9T:9|ERUKEQJ<y0*2on_!Fdfa49w<N+77Y5`Zz>eE(`g`cXTyp1HQA~ZdPxwLW##>#G4=EX~zmNBtQ+mWhb6Bp9lvjzs$buj)y4L$$EdwrGiuJgj{A%95j`ZnQC+UNw$WvNLS(B$p3433ra>h;TZ$xkaBDV<}>TQAnhiGNCJsymGUqh9RBGM$ZJhE{WXjwPLFcF<C?&8;XJEY5`^d7I8h$EFLw`%klzzDT=W@jjoXeqXJ4E{7g|ewO_>W}JZ+7A:mrhH")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 fits6))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
