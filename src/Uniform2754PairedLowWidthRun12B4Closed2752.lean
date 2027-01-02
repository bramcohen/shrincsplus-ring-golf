import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B5.result
def raw := trimStage Profile17B7.data 12 8 4 source
def mask : Nat := 0x20800000000000c70000000000031c00000000001c70000001c20873c00020870873cf0000000000000000000000000020000000000021800000000001870000001820871c00000020001860000001800871c00021871873cf0821863c61cf3c00000000000000000000000020c00000000000830000000800071c00000830821c70000001c00871c00000830821c70020871c71cf3c00831c71c73cf00000000000008000000000018600000008000618000000600218600008618618e38000000400030c00018218018e38218618e18e39e18618638c39e7800000000000870000000800871c00000020821c70000821c21cf3c00821c71c73cf0001863c21cf3c00831c71c73cf0871cf3cf1cf3c61c73cf3cf7df00000000000410000000400010400000010010c30000000400430c00010430430c30000000000020800010430010c30410c30c30c71c10430c70831c70000000000008600000018008638000000218218600008018018e38008218618638e00010030010c30008618e10638e08618e38e39e78618638e30e79e0000000820871c00020870863cf0000061c71cf3c008718f1873cf0861cf3cf3cf3c218618e10e79e0861cf3ce3cf3c73cf3cf3cf7df1cf3cf7de3df7c000000600018e00018038618e38000218638638e00418638439e78018638e38e79e10430c70031c70618e38e30e79e18e39e79e79e78e38e79e71e7be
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
