import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B5.result
def raw := trimStage Profile17B7.data 11 8 4 source
def mask : Nat := 0x800000000000830000000000020800000000000c30000000c20871c00000870823cf0000000000000000000000000020000000000020800000000000860000000820871c00000000001860000001800871c00020871873cf0021863c61cf3c00000000000000000000000020800000000000030000000800071c00000020801c70000001c00871c00000030821c70000871c71c73c00831c71c73cf00000000000008000000000018600000008000618000000600018600008218618e38000000400010400008218018e38208618e18e38e18618638439e7800000000000830000000800071c00000020801c70000821c21cf3c00821c71c73cf0001821c21cf3c00821871c73cf0871c73cf1cf3c61c73cf3cf3df00000000000010000000000010400000010000430000000400430c00010430410c30000000000020800010430010c30410c30c30c71c10430c70831c70000000000008600000008000618000000208018600008018018e38000218618638e00000030010c30008218610638e08618e38e38e78618638e30e79e0000000800071c00020070863cf0000021c71c73c008618f1873cf0061c73cf1cf3c008618e10e79e0861c73ce1cf3c63cf3cf3cf7df1cf3cf7de3df7c000000600018e00000018618e38000018618638e00018638439e78018638e38e79e00430430031c70418638e30e79e18e38e79e39e78e38e79e71e7be
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 5
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
