import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B4.result
def raw := trimStage Profile17B7.data 12 8 3 source
def mask : Nat := 0x20020030000c30000000800020800000020000821c01c01c00071cf00700f0003cf0000000000000000000000000000000000800020800000020000821801c01c00071c00020060001821801801c000718f00f00f0003cf3c03c03c000f3c00000000000000000000000000000000020000c30000800c00071c30030070001c70801c01c00071c20030070001c71c01c03c000f3cf00f00f0003cf00000000000208000000200008208018018000618200200600018638018038000e38400400400010418018038000e18e00e00e00078e78038078001e7800000000000820000801c00071c20030070001c71801c01c00071c700700f0003cf1c01c03c000f3c700700f0003cf3c03c03c000f3cf00f01f0007df00000000000410000000400010410010030000c30400400400030430030030000c30000000800020030030030000c31c01c01c00071c70070070001c70000000200008200008018000618200600600018618018038000e38e00e00e00038e10030030000c30600600e00038e38038078001e78e01e01e00079e0000801c00071c60070070001c71c01c01c000f3c700f00f0003cf3c03c03c000f3ce00e00e00038e3c03c03c000f3df01f01f0007df7c07c07c001f7c000600600018618018038000e38600e00e00038e38038038001e38e00e01e00079e30070070001c70e00e01e00079e78078078001e79e01e03e000fbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 4 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 4 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 3
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h3 : x < 7
  · exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
