import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B5.result
def raw := trimStage Profile28B7.data 21 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "VIu?PAe^)-&KcL`+&GE#Fs5Qzt(RY7;&1@gJl)5LQ1g=u*;qlld(j{T!Ntk_lB##qzVizsaVW$XiqGq-7l0TdHtTPYbNPGxS%{}cnChq1he03{YIvOX86N5-YRup!nJO+Bd1Jq{Xc^oudpsxZn$4;_~Sf2v!wFx`>QTnAW#i%8d)ZUw3bi^+VG}XMUWeos*{P06MVS@Y|0q%^bz26n4<APPFuF<mk8+>k>kfac5AZt1vuKHB@l8zG%8W64ShlErjss(xeEj4sNHhBcaoxpx;f^zy^0oLYfU7wBqJLaB`t3Vk1pljJvmSHf6+|SkMnlsHp=T(4hkXjN=ioR|YUVw<k9tAoz}(#61!j5>oE>i80`qGV<OEE`qJx}b9p9t|8sw*rHQ^OR)m")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
