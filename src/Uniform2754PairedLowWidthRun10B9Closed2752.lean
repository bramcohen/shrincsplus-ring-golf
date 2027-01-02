import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B10.result
def raw := trimStage Profile17B9.data 10 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "pa3RxqP{cTO3%3zeO5xJenbVr}FmJWC*VJ>{lY`efjmZB^WDIMML46=~2O9`MCE4o3NOFf0vVGa$18+6Kg}6x^{do=kV}*<`_0$}P--Gny~U}+7IFX9$ibWCXsSg8zZ~IK_^!)#l<#cHfA`h{wn&XB_D-|I_r;Us{R&")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
