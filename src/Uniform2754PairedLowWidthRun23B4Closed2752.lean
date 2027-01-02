import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B5.result
def raw := trimStage Profile28B7.data 23 8 4 source
def mask : Nat := 0x20001c700000018000f3c00000070823cf0000801c008f3c00861cf1c73cf0000801c018f3c000208f0873cf1863cf3cf3df7c61cf3cf3cf7df0000001800071c00000060023cf0000821c618f3c00020870063cf1821c73c73df7c000200600638e0821c63c21df7c71cf3df3cf7df1c73cf7ce3df7c00000070821c70000821c218f3c00020871c73cf0821c63c61cf3c21c71cf1c73df0821c63c21cf3c21871cf1c73cf1c71cf3cf3df7c71cf3cf3cf7df00000018218e38000608e00638e00018638618e38200618e00638e18638e38e39e78000410c00430c18638638439e78e38e39e38efbe38e38e78c7bef800060871873cf0821c63c61cf3c21871cf3c73cf1863c73c73df7c71cf3cf3cf7df1863c73c63df7c71cf3cf3cf7df3cf3cf7df3df7cf3cf3df7cf7df00000010010c30000400c00430c00010430431c70400410c00c71c10430c70c31c70000000800061810430c70031c70c31c31c71cf3c30c70c70873cf0000208618638e00018638618e38018618e38638e18638638439e78618e38e38e79e10430430031c70618e38e30e79e38e38e79e39e78e38e39e70e79e0821c63c71cf3c618f1cf1cf7df1871cf3cf3df7c71cf3df38f7df3cf3cf7df3df7ce38e39e30e79e3cf3cf7ce3df7cf3df7df7dffff3cf7df7de7fffc010618e38e79e18638e78e39e78618e38e38e79e38e38e78c79e78e38e79e79efbe30c30c70873cf0e38e39e71e79e39e79ef9e7bef9e79e7be71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
