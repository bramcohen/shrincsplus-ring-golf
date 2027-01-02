import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B7.result
def raw := trimStage Profile28B7.data 27 9 6 source
def mask : Nat := 0x820000000800030c00000820821c70000021c00871c60821c71c73cf0000821c00871c20821c70873c73c71cf3cf3cf3cf1cf3cf3cf3cf0000000800061800000020021c70820861c61871c00020870061c71871c73c71cf3c00020860021861861873c21cf3cf1cf3df3cf7df3cf3cf7ce3df7c00000020821c70000821c20871c20821c71c31c70821c71c21cf3c71c71c71c73cf1861c71c21cf3c71c71c71c73cf3cf1cf3cf3cf3cf3c73cf3cf3cf00000218208618000208600618618618618618e38618618e00638e38638e38e38e38000410c00430c18618e38438e38e38e39e38e79e38e38e78c39e7820821c71c71c71861c71c71cf3c71c71c71c73cf1c71c73c73cf3cf3cf3cf3cf3cf1c73cf3c63cf3cf3c73cf3cf3cf3cf3cf7cf3df7cf3cf7df7cf7df00000010410c30000410400430c10410430430c30410410c00c30c30c30c30c31c70000000800020830c30c30031c30c30c71c31c71c30c31c70871c70008218618618e08618638618e38618638e38638e18618638438e38e38e38e38e78e10410c30030c30638638e30e38e38e39e79e39e78e38e79e30e79e1861c73c71cf3c61c73cf1cf3cf3cf1cf3cf3cf3cf3cf3cf38f7df3cf3df7df3df7ce38e39e10e79e3cf3cf3ce3df7df7df7df7df7df7df7df7de7df7c618638e38e38e18638e38e39e78e38e38e38e79e38e38e78c39e78e78e79e79e79e30c30c70071c70e38e79e30e79e79e79e79e7bef9e79e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
