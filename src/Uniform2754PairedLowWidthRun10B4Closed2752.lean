import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B5.result
def raw := trimStage Profile17B7.data 10 8 4 source
def mask : Nat := 0x830000000000020800000000000820000000820071c00000870821cf0000000000000000000000000000000000000000800000000000820000000800071c00000000001860000000800871c00020871873cf0001861c61cf3c00000000000000000000000000800000000000020000000000071c00000020801c70000000800871c00000020801c70000031c70c71c00821c71c73cf00000000000008000000000008600000000000618000000200018600000218618e38000000400010400008018018e38008618e18638e08618638439e7800000000000020000000800071c00000000800c70000001c20873c00001871c71cf0000821c01cf3c00021871873cf0861c73cf1cf3c21c73cf3cf3cf00000000000010000000000010400000010000430000000400030c00010430410c30000000000020800010430010c30410430c30c71c10430c30831c70000000000008600000008000618000000208018600000018018e38000218618638e00000010010c30000218610638e00618e38e38e38218638e30e79e0000000000071c00000070861cf0000021c60873c000618f1873cf0061c71cf1cf3c008618e10e38e0061c73ce1cf3c61c73cf3cf7df18f3cf3ce3df7c000000000018e00000018418e38000018618638e00018638439e78018638e38e79e00430430031c70018638e30e79e18e38e79e39e78638e79e71e7be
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
