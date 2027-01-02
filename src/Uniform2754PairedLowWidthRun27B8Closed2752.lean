import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B9.result
def raw := trimStage Profile28B9.data 27 9 8 source
def mask : Nat := 0x20800000000000820000000800030c00000870821c70000000800070800000020001c70820871c71cf3c20861cf1c73cf0000000000020800000000000820000000800871c00000020001c60820861c61cf3c00000020001860000821c01871c61871cf1c73cf1861c73c61cf3c00000000000820000000800871c00000820821c70000821c00871c20821c71c71c70000821c01c71c00821c70831c71c71c71c71cf3c71c71cf1c73cf00000000000618000000600218600000218218618000208600618618618638618e38000000400010408218638018e38618e38e38e38e18638e38439e3800000820821c70000821c21c71c20821c71c71c70861c71c61cf3c71c73cf3c73cf0861c73c21cf3c61c71cf1c73cf1cf3cf3cf3cf3cf3cf3cf3cf7cf00000000000410000000400010400000410410c30000410400430c10410c30c30c30000000000020010410430010c30c30c30c30c71c30c30c30831c70000000200018600008218018638008218618618e00218638018e38618638e38638e00010430010c30218618e10638e18e38e38e39e38638e38e30e78e0020861c618f3c218618f1873cf1861c73cf1cf3c61871cf18f3cf1cf3cf3cf3cf3c618e38e10e78e18f1cf3ce3cf3cf3cf3df3cf7df3cf3df7de3df7c000018618638e00618638638e38618638e38e38e18638e38439e78e38e38e38e79e10430c30031c70638e38e30e79e38e39e79e79e78e38e79e71e79e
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B8
