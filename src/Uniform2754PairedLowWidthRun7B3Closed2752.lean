import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B4.result
def raw := trimStage Profile17B7.data 7 8 3 source
def mask : Nat := 0x830c00000830041c70000000000000000000000000000000000000000000000000000000000000000830c00000000000000000000800020800010830041c70420c41c000f3c00000000000000000000000000000000000000000000000000000000000000000c30000000800030c00000020000c30000400c01071c10830070001c700000000000000000000000000000000000000208000000000008000000008010618000000400010000008018000618008210600838e08418838000e3800000000000000000000000000800000000000c30000000c00071c00000030041c70000801c00071c00030070001c70420c41c020f3c310700f0003cf00000000000000000000000000000000000010410000000400010400000410020c30000000000000000410030000c30010420c00030c10830070001c70000000000000000000000000208000000200008600008018000618000200600018e00010010000c10200600600018608418038000e38620e00e00038e0000000000000800000020001c70000000c00071c00020070001cf0020c01c000f3c210600e00038e0841c03c000f3c310720f0003cf1c83c07c001f7c000000000008600000018000618000200600018e00018038000e38210600e00038e10030030001c30600e00e00038e18838078001e78e01e01e00079e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 5 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 5 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 5
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B3
