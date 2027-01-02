import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B3.result
def raw := trimStage Profile28B7.data 23 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4Y3zPMdgi`md2R<<wX~=Rd~>=x}h`gD-~L@@xjb^H(wRxItz@5EAlY0v`Nkp?7%16G=h-MWMD2!rH8LkM?%kGeT)v9v_gs#k>tvj{")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B2
