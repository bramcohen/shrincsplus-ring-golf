import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B5.result
def raw := trimStage Profile17B7.data 9 8 4 source
def mask : Nat := 0x20000000000020800000000000820000000800071c00000030821c70000000000000000000000000000000000000000800000000000820000000800071c00000000000860000000800071c00000870861cf0000821c61cf3c00000000000000000000000000800000000000000000000000031c00000000800c70000000800071c00000020001c70000020c70c71c00821c71c71cf00000000000000000000000008200000000000218000000200018600000018218638000000400010400000018018e38000618e18638e08618638438e3800000000000020000000000071c00000000000c70000001c00871c00000871c31c70000821c01cf3c00021871871cf0060c71cf1cf3c21c73cf3c73cf00000000000000000000000010400000000000410000000400010c00000410410c30000000000020800010030010c30010410c30c71c10430c30831c70000000000000200000008000618000000008018600000018018e38000018618638e00000010010c30000218610638e00618e38e18e38018638e30e39e0000000000021c00000060821cf0000020860871c00020871873cf0020871cf1cf3c000618e10e38e0061c73c61cf3c61c73cf3cf3df18f3cf3ce3df7c000000000018600000018018e38000018618638e00018638438e78018638e38e39e00010430031c70018638e30e79e18e38e79e39e78638e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
