import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B9.result
def raw := trimStage Profile17B9.data 14 8 8 source
def mask : Nat := 0x20000000000000000000000000000000000800031c00000820821c70000000000000000000000000000000000000000000000000000020000000800061c00000000000800000000800061800000870861c70020861c218f1c00000000000000000000000000000000000000000000000000020c00000000800c30000000800071c00000000000c30020070c70c71c00821c71c71c700000000000000000000000000200000000000218000000000018600000218618618000000000010400000218018618008618618638e08618638438e3800000000000020000000000031c00000000800c70000021c00871c00801c71c71c70000821c01871c00801871871c70871c71cf1cf3c21c73cf3c73cf00000000000000000000000000400000000000410000000400010400000410410c30000000000000000000410010c30010430c30c30c00410c30031c30000000000000200000000000618000000008018600000018018618008018618618e00000010010c30000018610618608618e38e18e38018638e30638e0000000000021c00000060861c70000020860871c00821871873cf0861871cf1cf3c008618e00638e0861871c61cf3c63c73cf3cf3cf18f1cf3ce3df7c000000000018600000018018e38000018618618e00018638438e38018638e38e38e00410430030c30018638e30e38e18e38e38e39e78638e79e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B8
