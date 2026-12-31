import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B9.result
def raw := trimStage Profile17B9.data 15 8 8 source
def mask : Nat := 0x820000000000000000000000000800000000820071c00000820821c70000000000000000000000000000000000000000800000000000820000000800871c00000000000820000000800071800020870861c70020861c21cf3c00000000000000000000000000800000000000000000000000030c00000820800c70000000800871c00000820000c30020071c70c71c00821c71c71c700000000000000000000000008200000000000618000000200018600000218618618000000000010400000218018618018618e18638e08618638438e3800000000000020000000800071c00000000800c70000021c01871c00821c71c71c70000821c01cf1c00821c71871c70871c71cf1cf3c61c73cf3c73cf00000000000000000000000010400000000000410000000400010400000410410c30000000000000000000410010c30410430c30c30c10410c30031c30000000000000200000008000618000000008018600000018018618008018618618e00000010010c30008018610618608618e38e18e38218638e30e38e0000000000061c00000860861c70000061c61871c00861871873cf0861c71cf1cf3c018618e00638e0861c71c61cf3c63c73cf3cf3cf18f3cf3ce3df7c000000000018600000018018e38000018618638e00418638438e38018638e38e38e00410430031c30018638e30e38e18e38e39e39e78e38e79e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
