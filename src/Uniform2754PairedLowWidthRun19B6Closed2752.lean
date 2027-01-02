import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B7.result
def raw := trimStage Profile28B7.data 19 8 6 source
def mask : Nat := 0x820000000000020c00000820821c70000000800070c00000820021c70820871c71cf3c21861cf1c73cf0000000000000000000000000820000000800871c00000020021c70020861c61c71c00000020001860000861c01871c61871cf1c73cf1871c73c63df3c00000000000820000000800071c00000820800c70000021c00871c20821c71c71c70020821c01c71c00821c71c71c71c71c71c71cf3c71c73cf3c73cf00000000000218000000200218600000218618618000208600618618618638618e38000000400430408618638418e38618e38e38e79e18e38e38c39e7800000020821c70000821c21c71c00821c71c71c70861c71c61cf3c71c73cf3c73cf1861c73c61cf3c61c73cf1c73cf3cf1cf3cf3cf3cf3cf3cf3cf7df00000000000410000000400410c00000410410c30000410400430c10410c30c30c30000000000020810410c30030c30c30c31c30c71c30c30c70831c70000000200018600008218218638008018618618e00618638418e38618638e38e38e00410430010c30618638e10638e38e38e38e39e78e38e38e30e79e0020861c61873c218618f1873cf1861c71cf1cf3c61c73cf18f3cf1cf1cf3cf3cf7c618e38e10e79e1cf3cf3ce3cf3cf3cf7df7cf7df3cf3df7de7df7c000018618638e00618638638e38618638e38e38e18e38e38c39e78e38e78e78e79e10c30c70031c70e38e38e30e79e39e39e79e79e78e79e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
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
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 2
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 6
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
