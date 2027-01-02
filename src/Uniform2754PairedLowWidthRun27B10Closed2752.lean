import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 27)
def raw := trimStage Profile28B9.data 27 9 10 source
def mask : Nat := (eval% MaskColumns.widthMask "cIvLJ!+M$x{f!aL~ovMhdbo1^&TuUNuwR+RmqAu``x0W#cDlqBL!W5EX_*VE{BvW}:||UdwYw|1G2;%dJovdAkcgaVc|~qbA*8V6yso~#(c;hg)@E*T4xsV2ajAmEb*m:)Sn#Z)kQovyb}gvN:xMx:!A4y!Z%7w835HWoh+PR~uv_{pO9ZoRLP(E:Q<Wcpv@F=!BHqYQX")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
