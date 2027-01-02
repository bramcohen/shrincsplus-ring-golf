import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B4.result
def raw := trimStage Profile28B7.data 21 8 3 source
def mask : Nat := 0x800020070030070001c71800801c000708f00f00f0003cf1c01c01c00071cf0070070001c77c03c03c000f3df00f00f0003cf0800800800020860020060001821c01c01c00071c60070070001c67c03c03c000f3c60060060001863c01c03c000f1df01f01f0007df7c07c07c001f7c20020030000c31800c01c00071c70070070001c71c01c01c00071cf00f00f0003cf3c01c03c000f1cf00700f0003c77c03c07c001f3df01f01f0007df18018018000618600600600018638038038000e38e00600e00038678038078001e38c00c00c00030438038038000e3be01e01e00079ef80780f8001e7870070070001c71c01c03c000f1cf00f00f0003cf3c03c03c000f3df00f00f0007cf3c03c03c000f3cf00f00f0003cf7c07c07c001f7df01f01f0007df10010010000c10400400c00030430030030000c30c00c00c00030c70070070001c70800800800020870030070001c33c01c01c00071cf00700f0003c70600600600018618018038000e38e00e00e00038e38038038000e39e00e01e00079e30030030000c30e00e00e00038e78078078001e79e01e01e00079e1c01c03c000f3cf00f00f0003cf3c03c03c000f3cf00f01f0007cf7c07c07c001f7de01e01e00079e7c07c07c001f7ff01f01f0007dffc07c0fc003f7ce00e00e00038e38038038001e39e01e01e00079e78078078001e79e01e01e00079e70070070001c71e01e01e00079ef80f80f8003efbe03e03e000fbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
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
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 6
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
