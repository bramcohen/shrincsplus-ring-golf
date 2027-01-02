import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B4.result
def raw := trimStage Profile28B7.data 18 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "7=?1x&*0D{0?3fkKJl}{8uLN~)<tPQ!e!KhWeUIa@c?y?5jKSSa3jL8E4aqiFmx4h$=!k`)=MR&Aah=`yE^X~Swj;>Apr&kOx&1jgiew>{g+PKte!A1#Yxebn5Tz|HxA$q7%8SR%-448JZ{41ks;>!xR|N@N*1)YL7}HG~elk7o1$zHybFj7#u?Z%~%3pS`aKzZB>aUdAVLdA~qkj!mIO0Mdb&%Uz")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits5))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
