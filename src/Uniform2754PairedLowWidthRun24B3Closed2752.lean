import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B4.result
def raw := trimStage Profile28B7.data 24 8 3 source
def mask : Nat := 0x200000200008208008008000208f0070070001c71c01c01c00071cf00f00f0003cf3c01c01c00071cf00700f0003c77c03c03c000f3df00f01f0007cf1800801800071860060070001c63c01c03c000f1c70070070001c67c03c07c001f3ce0060060001863c03c03c000f1df01f01f0007df7c07c07c001f7c20030070001c71c01c01c00071c70070070001c73c01c03c000f1df00f00f0003cf3c03c03c000f1cf00f00f0003c77c07c07c001f7df01f01f0007df18018018000618600600600018638038038000e38e00e00e000386f8078078001e78c00c00c00030478038038000e3be01e03e000f9ef80f80f8003e7870070070001c73c03c03c000f3cf00f00f0003cf3c03c03c000f3df00f01f0007df7c03c07c001f3cf00f00f0003cffc07c07c001f7ff01f01f0007df30010030000c30c00c00c00030c70030030000c30c00c00c00030c70070070001c70800800800020870070070001c33c01c03c000f1cf00700f0003c70600600600038638038038000e38e00e00e00038e38038038000e39e01e01e00079e30030070001c30e00e00e00038e78078078001e79e01e01e00079e3c03c03c000f3cf00f00f0003cf7c03c07c001f3df01f01f0007cf7c07c07c001f7de01e01e00079e7c07c07c001f7ff01f03f000fdffc0fc0fc003ffce00e00e00038e38038078001e39e01e01e00079e78078078001e7be01e03e000f9e70070070001c71e01e01e00079ef80f80f8003efbe03e03e000fbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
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
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 2 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 6
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  by_cases h6 : x < 8
  · exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits8 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
