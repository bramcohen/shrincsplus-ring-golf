import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 12)
def raw := trimStage Profile17B9.data 12 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "1F0iAY(EuWujwhtV_Q)h3(mdDZn)KN)CAvE05Qh&:L~QsSV=f)K?Gnu{``8AQXkH2>>18QNw_$%?v>Tz5mg7@huAgyT:nvP5%*=;4g6*9}=q$6SG%SOAm2{RpUOM;nhvAd;^3+rKpf3P`0NwhLR")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B10
