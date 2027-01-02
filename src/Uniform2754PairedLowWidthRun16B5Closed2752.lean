import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B6.result
def raw := trimStage Profile17B7.data 16 8 5 source
def mask : Nat := 0x20000000000020c00000820821c70000000800071c00000020021c70020871c71cf3c20821c71c73cf0000000000000000000000000820000000800061c00000020021c70000861c61c71c00000020021860000821c01871c21871cf1c73cf1861c73c63cf3c00000000000820000000800071c00000000800c70000021c20c71c00801c71c71c70000821c21c71c00821c71c71c70871c71c71cf3c61c73cf3c73cf00000000000218000000200218600000218618618000208600618e08618638618e38000000400430c08618638418e38618638e38e39e18e38e38c39e7800000020821c70000821c21c71c00801c71c71c70821c71c61cf3c61c73c73c73cf0861c73c63cf3c61c73cf1c73cf1cf1cf3cf3cf3c73cf3cf3cf7df00000000000410000000400410c00000410410c30000410c00430c10410c30c30c70000000000020810410c30030c30c30c31c30c71c30c30c70831c70000000208218600008218218e38008018618618e00618638418e38618638e38e38e00410430030c30618638e30638e18e38e38e39e78638e38e30e79e0000861c61c73c218618f1873cf0861c71cf1cf3c61c73cf18f3cf1cf1cf3cf3cf7c618e38e10e79e18f1cf3ce3cf3cf3cf7df7cf7df3cf3df7de7df7c000018618638e00618638638e78418638e38e38e18e38e38c39e78e38e78e78e79e10c30c70831c70e38e38e30e79e39e39e79e79e78e79e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
