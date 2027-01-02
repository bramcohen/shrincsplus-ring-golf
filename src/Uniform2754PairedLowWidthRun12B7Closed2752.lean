import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B8.result
def raw := trimStage Profile17B7.data 12 8 7 source
def mask : Nat := 0x20000000000000000000000000000000000800031c00000820821c70000000000000000000000000000000000000000000000000000020000000800061c00000000000820000000800071800000870861c70020861c61cf3c00000000000000000000000000000000000000000000000000020c00000000800c30000000800871c00000000000c30020070c70c71c00821c71c71c700000000000000000000000000200000000000218000000000018600000218618618000000000010400000218018618008618618638e08618638438e3800000000000020000000000031c00000000800c70000021c00871c00801c71c71c70000821c01cf3c00801c71871c70870c71cf1cf3c21c73cf3c73cf00000000000000000000000010400000000000410000000400010400000410410c30000000000000000000410010c30010430c30c30c10410c30831c70000000000000200000000000618000000008018600000018018618008018618618e00000010010c30008018610618608618e38e18e38218638e30e38e0000000000021c00000060861c70000020860871c00821871873cf0060871cf1cf3c008618e00e38e0861871c61cf3c63c73cf3cf3cf18f1cf3ce3df7c000000000018600000018018e38000018618638e00018638438e38018638e38e38e00410c30031c70018638e30e38e18e38e39e39e78e38e79e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B7
