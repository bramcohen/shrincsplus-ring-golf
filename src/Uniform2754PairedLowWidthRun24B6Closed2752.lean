import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B7.result
def raw := trimStage Profile28B7.data 24 8 6 source
def mask : Nat := 0x20800000020000c30000000800871c20821c71c73cf0000001c00871c00820870821c71c71c73c71cf3c71c73cf1cf3cf0000000000020800000020001860000021820871c00000860021c71861871c71cf3c00000060021860821861c21cf1c71c73cf1cf7df1c73cf3c63df7c00000020000c70000020c00871c00800831c31c70820861c21c71c71c71c71c73cf0821c71c21cf3c21c31c71c73c71c71cf3cf1cf3c73c73cf3cf3cf00000008008618000008600618608218618618e38008618600638e18618e38e38e38000410400430c18618638438e38e38e38e38e79e38e38e78c39e7800820871861c70821c71c61cf3c61c71c71c73cf1871c73c73cf3c73c73cf3cf3cf1871cf3c63cf3c71c73cf3cf3cf3cf3cf3cf3df7cf3cf3cf3cf7df00000010010410000010400430c10410430410c30410410c00430c30c30c30c31c70000000800020810430c30031c30c30c31c31c71c30c30c70871c70000008618218600218618618e38618618618638e18618638438e38638638e38e38e10410430030c30618638e30e38e38e38e38e39e78e38e79e30e79e0861871c71cf3c61871cf1cf3cf1c71cf3cf3cf3c73cf3cf38f7df3cf3cf3cf3df7ce38e38e10e79e3cf3cf3ce3df7cf7cf7df7df7df7df3df7de7df7c018618e18638e18638e38e39e78638e38e38e39e38e38e78c39e78e38e79e79e79e30c30c70031c70e38e79e30e79e79e79e79e7be79e79e79e71efbe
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B6
