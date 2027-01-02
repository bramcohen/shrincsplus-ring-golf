import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B7.result
def raw := trimStage Profile17B7.data 10 8 6 source
def mask : Nat := 0x30c00000820821c70000000000000000000000000000000000000000000000000000020000000000021c00000000000820000000800071800000870871c70020861c61cf3c00000000000000000000000000000000000000000000000000020c00000000800c30000000800871c00000000800c30020070c70c71c00821c71c71c700000000000000000000000000200000000000218000000000018600000218618618000000000010400000218018618018618618638e08618638438e3800000000000000000000000021c00000000800c30000020820871c00801c31c31c70000861c01c73c00801c71871c70870c71cf1cf3c21c73cf3cf3cf00000000000000000000000000400000000000410000000400010400000410410c30000000000000000000410010c30010430c30c31c10410c30831c70000000000000200000000000618000000008008600000218018618008018618618e00000010010c30008018610618e08618e38e18e38218638e30e38e0000000000021c00000020821c70000020860871c00821871873cf0060871cf1cf3c018618e10e38e08618f1ce1cf3c63c73cf3cf3cf18f1cf3ce3df7c000000000018600000018418e38000018618618e00018638438e38018638e38e38e00410c30031c70018638e30e38e18e39e39e39e78e38e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B6
