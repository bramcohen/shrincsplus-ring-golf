import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B5.result
def raw := trimStage Profile28B7.data 20 8 4 source
def mask : Nat := 0x820000000800071c00000020001c70000001c008f3c000208f1c73cf0000001c008f3c00020870823cf0821c73c73cf3c61871cf1cf7df0000000800061c00000060001c700000018208f3c00020070023cf0821863c71df7c000000600238e0001863c21cf3c61871df3cf7df1863cf7c63df7c00000020001c70000001c00873c00000870821c70000821c21cf3c00871c71c73cf0001c63c21cf3c00871c71c73cf1c71cf3cf3df7c71c73cf3cf7df00000018000638000200600638e00018618618e38000608e00638e18618638e39e78000400c00430c18618638439e78e18e39e38e79e38e38e78c3bef800020870823cf0001863c61cf3c00831c71c73cf1861c73c63cf7c71c73cf3cf7df1863c73c63df7c61c73cf3cf3cf1cf3cf7cf3df7cf3cf3df3cf7df00000010000c30000400c00430c00010430410c30000410c00431c10430c70c31c70000000800060810430430031c70c30c31c31c71c30c30c70873c70000000608238e00018238618e38008618618638e08218638439e78618638e38e79e00010430031c70618638e30e79e38e38e78e39e78e38e39e30e79e0001863c61cf3c218718f1cf7df0861cf3cf3cf7c618f3cf38f7df1cf3cf7cf3df7c618e39e10e79e1cf3cf7ce3df7cf3cf7df7df7df3cf7df7de7fffc000618e18639e10638638e39e78618638e38e79e18638e78c39e78e38e79e79e79e30c30c70071c70e38e39e30e79e39e79e79e7bef8e79e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(20+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 20 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 1 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 2 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 2
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 5
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  by_cases h5 : x < 7
  · exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
