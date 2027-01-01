import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 23)
def raw := trimStage Profile28B9.data 23 8 10 source
def mask : Nat := 0x820000000000020000000000000800000020820871c00000830821c70000000000000000000000000000000000000020800000000000820000000800871c00000000000800000000800060800020870861c70020861c21871c00000000000000000000000020800000000000820000000800030c00000820821c70000000800071c00000820000c30020871c70c71c00821c71c71c700000000000000000000000008200000000000618000000200018600008218218618000000000010000000018008618208618618638e08618638418e3800000000000820000000800871c00000820821c70000821c00871c00821c71c71c70000821c01871c00821871831c71871c71c71cf3c61c71c71c73cf00000000000000000000000000400000000000410000000000010400000410410c30000000000000000000010010c10010410c10c30c00410430010c30000000000000200000008000618000000208018600000018008618008218618618600000010000410000018600218608618618618e38018618610638e0000000800071c00020860861c70020861c60871c00861870873cf0871c71c71cf3c008618600638e0861c71c61cf3c71c73cf3cf3cf18f1cf3ce3cf3c000000000018600000018018e38000018618618e00018638018e38618638e38638e00010430010c30018638e10638e18e38e38e39e78638e38e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 3
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
