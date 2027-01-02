import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B4.result
def raw := trimStage Profile17B7.data 9 8 3 source
def mask : Nat := 0x820000000000000000000000000000020801c00071c31070070001c70000000000000000000000000000000000000000800000000000000000801c00071c00000020000800000801800070831070070003c71c01c03c000f3c00000000000000000000000000000000000000000000000800020800000030000c70000801c00071c00000030000c30c41c01c00071c700700f0003cf00000000000000000000000000000000008000618000000200018208418018000e38000000400010418018018000618620e00e00038e38038038001e3800000000000000000000800020c00000030000c70000801c00071c30070070001c71801c01c000f1c20070070001c71c03c03c000f3cf00f00f0003cf00000000000000000000000010000000010000410000400400010410030030000c30000000000020010030030000c30c00c01c00071c70070070001c70000000000000200000008000618000000600018600018018000618600600e00038e10010030000c30600600600038e38038038000e38e00e01e00079e0000000800021c00020070001c70800c01c00071c600700f0003cf1c01c03c000f3c600e00e00038e1c01c03c000f3cf00f01f0007df3c07c07c001f7c000000200018600018018000e38000600e00038e18038038000e38e00e00e00079e30030070001c70e00e00e00078e78078078001e79e01e01e00079e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 4 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 4
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
