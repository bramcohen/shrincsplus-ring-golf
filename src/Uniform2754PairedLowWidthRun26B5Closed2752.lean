import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B6.result
def raw := trimStage Profile28B7.data 26 9 5 source
def mask : Nat := 0x20000c30000000c00871c00000870821c70000821c00c71c61c71cf1c73cf0820821c01cf1c20821c71873cf3c71cf3cf3cf3cf3cf3cf3cf3cf0000001820871c00020870021c70820861c61cf1c20861870073cf1c71c73c73df3c00021860063861861c73c61cf3cf3cf3df3cf7df3cf3cf7ce3df7c00820870871c70821c71c21cf3c21c31c71c71c71871c73c71cf3c71c73cf3c73cf1871c73c61cf3c71c71cf1c73cf3cf1cf3cf3df3cf3cf3cf3cf7df00208618618e38208618618638e18618638618e38618618e10638e38e38e38e39e78410410c00430c18638e38438e38e38e39e38e79e38e38e78c79e7861c71cf1c73cf1c71c73c73cf3c71c73cf3c73cf1c73cf3c73cf3cf3cf3cf3cf7df3cf3cf3c63df3cf3cf3cf3cf3cf3cf3df7df3df7cf3cf7df7df7df00010430410c30410410c10c30c10410c30c30c30410c30c00c30c30c30c70c31c70000000800820830c30c30031c70c31c71c71c71c30c31c70871c70218618618638e18618638638e38618638e38e38e18638e38439e78e38e38e38e79e10430c30031c30e38e38e30e78e38e39e79e79e78e38e79e71e79e1871cf3cf3cf3cf3cf3cf3cf7df3cf3cf3cf3df7cf3cf3df38f7df3cf3df7df7df7ce38e39e31e79e3cf3df7ce3df7df7df7df7df7df7df7df7de7ff7c638e38e38e79e38e38e78e39e78e38e39e78e79e38e39e78c79e79e79e79e79e79e30c71c70871c70e78e79e71e79e79e79e79e7bef9e79e7be71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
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
  by_cases h5 : x < 6
  · exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
  by_cases h6 : x < 7
  · exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
