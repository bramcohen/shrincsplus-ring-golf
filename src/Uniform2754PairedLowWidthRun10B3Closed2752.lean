import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B4.result
def raw := trimStage Profile17B7.data 10 8 3 source
def mask : Nat := 0x20000820000000000020000000000000800800c01c00071c70070070003c70000000000000000000000000000000000000020800000000000800800801c00071c00000020000800800801c000718700700f0003cf3c03c03c000f3c00000000000000000000000000000000000000020000000800030800020030001c70800801c00071c00020030001c71c01c01c00071c700700f0003cf00000000000000000000000008200008018000618000000600018618018038000e38000400400010418018018000e18e00e00e00038e38038078001e3800000000000020000000800031c00020030001c70801c01c00071c70070070003cf1801c03c000f3c70070070001c73c03c03c000f3cf00f00f0003cf00000000000000000000000010400010010000410000400400010430030030000c30000000000020030030030000c30c00c01c00071c70070070001c70000000000008200000018000618000200600018608018018000618600600e00038e10010030000c30600600e00038e38038038000e38e00e01e00079e0000000800071c20020070001c70801c01c00073c600700f0003cf1c03c03c000f3ce00e00e00038e1c03c03c000f3cf00f01f0007df7c07c07c001f7c000000600018600018038000e38600600e00038e18038038000e38e00e01e00079e30030070001c70e00e00e00079e78078078001e79e01e01e000f9e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 3
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
