import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9Closed2752
import Uniform2754PairedLowDigitTest
import Uniform2754PairedLowWidthRun17B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B10.result
def raw := stage ClosedProfile17B9.data 17 8 9 source
def mask : Nat := 0x20000000000000000000000000000000000800071c00000820821c70000000000000000000000000000000000000000800000000000020000000800071c00000000000000000000800060800000870861c70020861c218f1c00000000000000000000000000000000000000000000000000020c00000820800c70000000800071c00000020000c30020071c70c71c00821c71c71c700000000000000000000000000200000000000218000000000018600000218218618000000000010400000018008618008618618638e00618638418e3800000000000020000000800071c00000000800c70000021c00871c00821c71c71c70000821c01871c00821871831c70871c71c71cf3c61c73cf3c73cf00000000000000000000000000400000000000410000000000010400000410410c30000000000000000000010010c10010410c10c30c00410430030c30000000000000200000000000618000000008018600000018008618008018618618e00000010010c10000018600218608618e18e18e38018638e30638e0000000000061c00000860861c70000061c60871c00821870873cf0861c71cf1cf3c008618e00638e0861871c61cf3c61c73cf3cf3cf18f1cf3ce3cf3c000000000018600000018018e38000018618638e00018638438e38018638e38e38e00410430030c30018638e30638e18e38e38e39e78638e38e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B9
