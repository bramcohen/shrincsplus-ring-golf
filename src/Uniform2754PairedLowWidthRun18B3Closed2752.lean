import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B4.result
def raw := trimStage Profile28B7.data 18 8 3 source
def mask : Nat := 0x20020020000c308008008000308f00700f0003c71800c01c00070870070070001c73c03c03c000f3cf00f00f0003cf0000000800020800000020000821801c01c00071c60060070001c63c03c03c000f3c60060060001861c01c01c000f1df01f01f0007df7c07c07c001f7c00000020000820800800c00070c70030070001c71c01c01c00071cf00700f0003cf1c01c03c000f1c70070070001c73c03c03c000f3df00f01f0007cf08008018000618600600600018638018038000e38600600e00038638038038000e38c00c00c00030438038038000e39e01e01e00079e78078078001e7820030070001c71c01c01c00071c700700f0003cf3c03c03c000f3cf00f00f0003cf3c03c03c000f3cf00f00f0003cf7c07c07c001f7df01f01f0007df10010010000410400400400010430030030000c30c00c00c00030c70070070001c70800800800020030030030001c31c01c01c00071c70070070001c70200600600018618018018000e18e00e00e00038e38038038000e38e00e00e00078e30030030000c30e00e00e00038e78078078001e79e01e01e00079e1c01c01c000f1cf00f00f0003cf3c03c03c000f3cf00f00f0003cf7c07c07c001f7de01e01e00078e3c03c07c001f3df01f01f0007df7c07c0fc003f7c600e00e00038e38038038000e38e00e01e00079e78078078001e79e01e01e00079e70070070001c71e01e01e00079ef80f80f8003efbe03e03e000fbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 5
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
