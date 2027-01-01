import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B10.result
def raw := trimStage Profile28B9.data 19 8 9 source
def mask : Nat := 0x820000000000000000000000000800000020820871c00000830821c70000000000000000000000000000000000000020800000000000820000000800871c00000000000800000000800071800020870861c70020861c218f1c00000000000000000000000000800000000000020000000800031c00000820821c70000000800871c00000820001c30020871c70c71c00821c71c71c700000000000000000000000008200000000000618000000200018600000218618618000000000010400000218018618218618e18638e08618638418e3800000000000820000000800871c00000820821c70000821c01871c00821c71c71c70000821c018f1c00821c71871c71871c71cf1cf3c61c73cf3c73cf00000000000000000000000010400000000000410000000400010400000410410c30000000000000000000410010c30410430c30c30c10410c30030c30000000000008200000008000618000000208018600000018018618008218618638e00000010010c10008018600618618618e38e18e38218638e30638e0000000800071c00020870861c70020061c61c71c00861871873cf0871c71cf1cf3c018618e00638e0861c71c61cf3c73c73cf3cf3cf18f3cf3ce3df7c000000200018600000018018e38000018618638e00418638438e38618638e38e38e00410430030c30418638e30e38e18e38e38e39e78e38e39e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 6
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B9
