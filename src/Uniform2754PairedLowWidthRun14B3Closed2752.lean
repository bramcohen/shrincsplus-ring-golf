import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B4.result
def raw := trimStage Profile17B7.data 14 8 3 source
def mask : Nat := 0x20060020070001c70000800800030820020030000c23c01c03c000f3cf00f00f0003cf0000000000000000000000000000800801800071c00020020001821c01c01c00071c20020060001821801c01c000718f00f00f0003cf7c03c07c001f3c00000000000000000000800020800000030000c30800801c00071c70070070001c71c01c01c00071c70070070001c73c01c03c000f3cf00f00f0003cf00000008000208000000200018218018018000618600600600018638038038000e38400400400030438038038000e39e00e01e00079e78078078001e7800000020000c30800801c00071c70070070001c71c01c03c000f3cf00f00f0003cf3c03c03c000f3c700700f0003cf3c03c03c001f3df01f01f0007df00000010000410000400400010410010030000c30400400c00030430030070001c70000000800020030030030000c31c01c01c00071c70070070001c70000000200018608018018000618600600600038e18018038000e38e00e00e00038e30030030000c30e00e00e00038e78038078001e79e01e01e00079e0801801c00071c600700f0003cf1c01c03c000f3cf00f00f0003cf3c03c03c001f7ce00e01e00078e3c03c03c000f3df01f01f0007df7c07c07c001f7c600600600038e18038038000e38e00e00e00038e38038078001e79e01e01e00079e70070070001c70e00e01e00079e78078078003e79e01e03e000fbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
