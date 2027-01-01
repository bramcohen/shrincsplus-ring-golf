import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B3.result
def raw := trimStage Profile28B7.data 24 8 2 source
def mask : Nat := 0xf00000000000000000000000000f00000000000000000000000000f0000000000000000000000000000000000000003c000000000000f0000000000003c00000000000000000000000007c00000000000000000000000007c000000000000000000000000000000000000001f0000000000007c000000000000f00000000000000000000000001f00000000000000000000000001f0000000000000000000000000000000000000007c000000000001f00000000000078000000000000000000000000078000000000000000000000000078000000000000000000000000000000000000003e00000000000078000000000001f00000000000000000000000001f00000000000000000000000001f0000000000000000000000000000000000000007c000000000001f00000000000070000000000000000000000000070000000000000000000000000070000000000000000000000000000000000000003c00000000000070000000000001e00000000000000000000000001e00000000000000000000000001e00000000000000000000000000000000000000078000000000001e0000000000007c0000000000000000000000000fc0000000000000000000000000fc000000000000000000000000000000000000003f000000000000fc000000000003e00000000000000000000000003e00000000000000000000000003e000000000000000000000000000000000000000f8000000000003e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 4 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 4
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
