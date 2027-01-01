import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B5.result
def raw := trimStage Profile28B7.data 21 8 4 source
def mask : Nat := 0x860000000800071c00000020001cf0000001c008f3c000208f1c73cf0000801c008f3c000208f0863cf0821c73c73cf7c618f1cf1cf7df0000000800061c00000060001c70000801c218f3c00020070063cf0821c63c71df7c000200600638e0821863c21df3c618f1df3cf7df1863cf7c63df7c00000020001c70000801c008f3c00000871c21c70001821c21cf3c20871c71c73cf0821c63c21cf3c20871c71c73cf1c71cf3cf3df7c71c73cf3cf7df00000018008638000200600638e00018638618e38000618e00638e18638638e39e78000400c00430c18618638439e78e18e39e38efbe38e38e78c3bef800020871863cf0021c63c61cf3c00871c71c73cf1861c73c73df7c71c73cf3cf7df1863c73c63df7c71c73cf3cf7df3cf3cf7cf3df7cf3cf3df3cf7df00000010010c30000400c00430c00010430410c70000410c00c71c10430c70c31c70000000800060810430c70031c70c30c31c31c73c30c30c70873cf0000000618638e00018638618e38008618e18638e18618638439e78618e38e38e79e00430430031c70618638e30e79e38e38e78e39e78e38e39e30e79e0021863c71cf3c61871cf1cf7df1861cf3cf3cf7c61cf3df38f7df1cf3cf7cf3df7c618e39e10e79e1cf3cf7ce3df7cf3cf7df7dffff3cf7df7de7fffc000618e18639e18638638e39e78618e38e38e79e38e38e78c39e78e38e79e79e79e30c30c70073c70e38e39e30e79e39e79e79e7bef8e79e7be71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B4
