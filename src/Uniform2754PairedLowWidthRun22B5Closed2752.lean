import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B6.result
def raw := trimStage Profile28B7.data 22 8 5 source
def mask : Nat := 0x820000000800030c00000020801c70000000c00871c20821c71c73cf0000021c00871c00820870833c71c71c73c73cf3c71c73cf1cf3cf0000000800021800000020021c70000821c21871c00020870061c71861c71c71cf3c00000860061860861861c61cf3c71c73cf3cf7df1c73cf3ce3df7c00000020821c70000821c21c71c00801c71c31c70821c71c21cf3c71c71c71c73cf0861c71c21cf3c21c71c71c73cf1c71cf3cf3cf3c73c73cf3cf3cf00000218208618000208608618e08618618618e38218618e00638e18618e38e38e38000410c00430c18618e38438e38e38e38e38e79e38e38e78c39e7800821c71c71cf0861c73c71cf3c61c71c71c73cf1c71c73c73cf3c73c73cf3cf3cf1873cf3c63cf3c73c73cf3cf3cf3cf3cf3cf3df7cf3cf7df7cf7df00000410410c30000410c10430c10410430c30c30410410c00c30c30c30c30c31c70000000800020810430c30031c30c30c71c31c71c30c31c70871c70008218618638e08618638618e38618618638638e18618e38438e38638e38e38e39e10410c30030c30638638e30e38e38e39e79e39e78e38e79e70e79e1861c73c71cf3c61c73cf1cf3cf1cf1cf3cf3cf3cf3cf3cf38f7df3cf3df3df3df7ce38e39e30e79e3cf3cf3ce3df7cf7cf7df7df7df3df7df7de7df7c618638e38e38e18e38e38e39e78e38e38e38e79e38e38e78c79e78e38e79e79e79e30c30c70871c70e38e79e71e79e79e79e79e7bef9e79e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(22+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 22 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B5
