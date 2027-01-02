import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 28)
def raw := trimStage Profile28B9.data 28 9 10 source
def mask : Nat := (eval% MaskColumns.widthMask "1N6JE!W=*F^hH{r#N_n%m%WOz$LFAnhs?)XB#_*1Xn#0Eixs9!y{p:0{Pz$Y08gXohZNQi15I%244Iab<Uf)sWmSlcU>BQ?H?PH+jTTZ0J<rwKJ}fynN*s4C#o5wi4E6$(K8#*rhZ5;;CHe;P&>+5jTBayH6pK$XCG!9pG>%Gh4*3n#F;d2&kPnFW@BH#0eJU:;NJhDeO;W20<G:kLmZxXH5@lhi")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits6))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
