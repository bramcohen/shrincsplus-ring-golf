import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7Closed2752
import Uniform2754PairedLowDigitTest
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B5.result
def raw := trimStage ClosedProfile28B7.data 28 9 4 source
def mask : Nat := 0x70023cf0000803c018f3c000208f1c73cf0001c23c21cf3c618f3cf3cf7df0001c23c01cf3c20871cf18f7cf3cf3cf7cf3df7cf3cf3df3cf7df0000801c218f3c000608f0063cf0821863c61df7c208618f0077df1863cf7cf3df7c000608e00679e1863c67c63df7cf3df3df3dffff3cf7cf7ce7fffc00020871863cf0821c63c61cf3c20871cf1c73cf1861c73c71df7c71c73cf3cf7df1861c73c63df7c71c71cf1c77df1cf3cf7cf3df7cf3cf3df3cf7df00018638618e38200618e18638e18618638e39e78618e18e10e79e38638e78e3bef8000410c00c71c18638e78439e78e39e3be39efbe38e78ef8c7bef820871cf1c73cf1863c73c73df7c71c73cf3cf7df1c73cf7cf3df7cf3cf3df3cf7df1c73cf7c63df7c73cf3df3cf7df3cf3df7df7fffcf3df7df7dffff00010430410c30000410c10c71c10430c30c31c70410c11c00c71c30c30c70c71c70000800800861830430c70031c70c31c71c71cf3c30c71c70873cf0000618e18638e18638638639e78618638e38e79e18638e78439e78e38e39e38e79e10430c70031c70638e39e30e79e38e79e79e7bef8e38e79e71ef9e1863c73cf3df7c71cf3df3cf7df1cf3cf7cf3df7cf3cf3df39f7df3cf3df7df7fffce38e39e31ef9e3cf3cf7ce3df7df7df7ff7dffff7df7dffde7fffc618e39e38e79e38e38e78e39e78e38e39e78e79e38e78e78c7bef8e39e79e79efbe30c70c70873cf0e39e79e71efbe79e79ef9e7bef9e79e7be71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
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
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 1 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 1 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 1 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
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
  by_cases h5 : x < 6
  · exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
  by_cases h6 : x < 7
  · exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
  by_cases h7 : x < 8
  · exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits8 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
