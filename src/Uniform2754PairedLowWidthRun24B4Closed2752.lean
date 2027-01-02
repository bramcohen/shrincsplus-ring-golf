import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B5.result
def raw := trimStage Profile28B7.data 24 8 4 source
def mask : Nat := 0x20001c70000001c008f3c00000070823cf0000801c008f3c20871cf1cf3cf0000823c018f3c000608f0873cf1c73cf3cf3df7c71cf3df3cf7df0000001800071c00020070023cf0000821c618f3c00060870063cf1861c77c73df7c000600e00638e1821c63c61df7c71cf3df3cf7df1c73cf7ce7df7c00000070821c70000821c21cf3c00021871c73cf0821c63c61cf3c21c71cf3c77df0821c73c21df3c21871cf1c73cf1c73cf3cf3df7c71cf3df3cf7df00008018218e38000608e08638e00218638618e38208618e00638e18638e78e39e78000410c00430c18638638439e78e38e39e38efbe38e38e78c7bef8000618f1c73cf0821c73c71cf3c21871cf3c73cf1c73c73c73df7c71cf3cf3cf7df1863cf7c63df7c71cf3cf3cf7df3cf3cf7df3fffcf3cf3df7cffff00000030410c30000410c10430c00010430c31c70410c10c00c71c30430c70c31c70000000800061810430c70031c70c31c31c71cf3c30c70c70873cf0000608618638e00018638618e38018618e38638e18638638439e78638e38e38e79e10430430031c70618e38e30e79e38e38e79e39e78e38e39e70e79e0821c63c71cf7c618f1cf1cf7df1873cf3cf3df7cf1cf3df38f7df3cf3cf7df3df7ce38e39e30e79e3cf3cf7ce3df7cf3df7df7dffff3df7df7de7fffc010618e38e79e18638e78e39e78638e39e38e79e38e38e78c79e78e39e79e79efbe30c70c70873cf0e38e79e71ef9e79e79ef9e7bef9e79e7be71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
