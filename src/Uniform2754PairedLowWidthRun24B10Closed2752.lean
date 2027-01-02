import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 24)
def raw := trimStage Profile28B9.data 24 8 10 source
def mask : Nat := 0x820000000000020000000000000800000020820871c00000870821c70000000000000000000000000000000000000020800000000000820000000800871c00000000000800000000800070800020870861c70020861c218f1c00000000000000000000000020800000000000820000000800030c00000830821c70000000800871c00000820001c30020871c70c71c20821c71c71c700000000000000000000000008200000008000618000000200018600008218218618000000000010000000218008618208618618638e08618638418e3800000000000820000000800871c00000820821c70000821c00871c20821c71c71c70000821c01871c00821c71831c71871c71c71cf3c61c71c71c73cf00000000000000000000000000400000000000410000000000010400000410410c30000000000000000000010010c10410410c10c30c00410430010c30000000000008200000008000618000000208018600000018008618008218618618600000010000410008218600218608618618618e38218618610638e0000000800871c00020870861c70020861c60c71c00861870873cf0871c71c71cf3c008618e00638e0861c71c61cf3c71c73cf3cf3cf18f1cf3ce3cf3c000000200018600000018018e38000018618618e00018638018e38618638e38e38e00410430010c30018638e10638e18e38e38e39e78638e38e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 7 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
