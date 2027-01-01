import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B10.result
def raw := trimStage Profile28B9.data 18 8 9 source
def mask : Nat := 0x820000000000000000000000000800000000820071c00000820821c70000000000000000000000000000000000000000800000000000820000000800871c00000000000800000000800060800020870861c70020861c218f1c00000000000000000000000000800000000000000000000000030c00000820800c70000000800871c00000020000c30020071c70c71c00821c71c71c700000000000000000000000008200000000000618000000200018600000218618618000000000010400000218008618018618618638e08618638418e3800000000000820000000800071c00000820801c70000021c00871c00821c71c71c70000821c01871c00821871871c70871c71c71cf3c61c73cf3c73cf00000000000000000000000010400000000000410000000400010400000410410c30000000000000000000410010c10410410c30c30c00410c30030c30000000000000200000008000618000000208018600000018018618008218618618e00000010010c10000018600618608618e38e18e38018638e30638e0000000800061c00000860861c70000061c60871c00861871873cf0861c71cf1cf3c008618e00638e0861871c61cf3c63c73cf3cf3cf18f1cf3ce3cf7c000000000018600000018018e38000018618638e00018638438e38418638e38e38e00410430030c30018638e30e38e18e38e38e39e78638e38e30e79e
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
