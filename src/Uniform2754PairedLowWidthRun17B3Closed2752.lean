import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7Closed2752
import Uniform2754PairedLowDigitTest
import Uniform2754PairedLowWidthRun17B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B4.result
def raw := stage ClosedProfile17B7.data 17 8 3 source
def mask : Nat := 0x200000200008200000008000208f0070070001c70800801c00070870030070001c33c03c03c000f3cf00f00f0003cf0000000000020800000020000821801801c00071c60020060001c23c01c03c000f3c60060060001821c01c01c00071df00f01f0007cf7c07c07c001f7c00000000000820800800800030830030070001c71c01c01c00071c70070070003c71c01c01c00071c70070070001c73c03c03c000f3cf00f00f0003cf00008018000618200200600018618018038000e38600600600018638038038000e38400400c00030438038038000e39e01e01e00079e78078078001e7820020070001c71c01c01c00071c70070070003cf3c03c03c000f3cf00f00f0003cf3c03c03c000f3cf00f00f0003cf7c07c07c001f7df01f01f0007df10010010000410400400400010430030030000c30c00c00c00030c70070070001c70800800800020030030030000c31c01c01c00071c70070070001c70200200600018618018018000618600600e00038e38038038000e38e00e00e00038e30030030000c30e00e00e00038e78078078001e79e01e01e00079e1801c01c00071c700f00f0003cf3c03c03c000f3cf00f00f0003cf7c07c07c001f7ce00e01e00078e3c03c07c001f3df01f01f0007df7c07c07c001f7c600600e00038e38038038000e38e00e00e00079e38078078001e79e01e01e00079e70070070001c71e01e01e00079ef80780f8003efbe03e03e000fbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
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
theorem fits5 : MaskColumns.fitsSlice mask raw 5 3 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 3 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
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
  by_cases h2 : x < 5
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h5 : x < 8
  · exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits8 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
