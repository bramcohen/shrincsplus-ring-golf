import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7Closed2752
import Uniform2754PairedLowDigitTest
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B6.result
def raw := trimStage ClosedProfile28B7.data 28 9 5 source
def mask : Nat := 0x20021c70000821c00871c20820c70c31c70820821c21cf3c71c71cf1c73cf0820861c01cf3c61c71cf1c73cf3cf3cf3cf3cf3cf3cf3cf3cf7cf0000821820871c20820870061c71861871c71cf3c60861870073cf1c71cf3cf3df7c20861860063861861c73c61cf3cf3cf3df3cf7df3cf3cf7ce3df7c20821c71c71c71861c71c61cf3c71c71c71c71c71c71c73c71cf3c71c73cf3c73cf1c71c73c61cf3c71c73cf1c73cf3cf3cf3cf3df7cf3cf3cf3cf7df08218618618e38618618e18638e18618638e38e38618618e10e38e38e38e38e39e78410410c00430c38638e38439e38e38e39e39e79e38e38e78c79e7871c71cf1c73cf1c71c73c73cf3c73c73cf3cf3cf3cf3cf3cf3df7cf3cf3cf3cf7df3cf3cf3c63df7cf3cf3cf3cf7cf3cf3df7df7df7cf3cf7df7df7df10410430410c30410410c10c30c30430c30c31c30c10c30c00c70c30c30c70c31c70000000800820830c30c70031c71c31c71c71c71c30c71c70871c70618618e18638e18618638638e38638638e38e38e38e38e38439e78e38e38e38e79e10c30c30031c70e38e38e30e78e38e39e79e79e78e38e79e71e79e1cf3cf3cf3cf3cf3cf3cf3cf7df3cf3cf3cf3df7cf3cf3df38f7df3df3df7df7df7ce38e39e31e79e3cf3df7ce3df7df7df7df7df7df7df7df7de7ff7ce38e38e38e79e38e38e78e39e78e38e79e78e79e38e79e78c79e79e79e79e79e79e30c71c70871c70e79e79e71e79e79e79ef9e7bef9e79e7be71efbe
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
