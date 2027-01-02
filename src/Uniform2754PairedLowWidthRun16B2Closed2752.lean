import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B3.result
def raw := trimStage Profile17B7.data 16 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "S9NSGNX4AjB%e;1=ObCIBt%N|pv@vd2min^Y*%1fP(#MsU3dq4Kb~dUs)FgjE{enggvPGi%B$FcNPK)Z^|u;RI(*squMA>nEQ}tg}ios`mV{N2a0o(")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B2
