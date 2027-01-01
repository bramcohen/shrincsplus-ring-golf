import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B4.result
def raw := trimStage Profile17B7.data 8 8 3 source
def mask : Nat := 0xc00030c00830070001c70000000000000000000000000000000000000000000000000000000000000800071c00000000000800000000800060800831070001c70c41c03c000f3c00000000000000000000000000000000000000000000000000020800000030000c30000000c00070c00000020000c30420c01c00071c31070070003cf00000000000000000000000000000000008000218000000200008200208018000618000000400010408018018000618210600e00038e18838038000e3800000000000000000000000020800000020000c30000801c00071c00830070001c70801c01c00071c20070070001c70c41c03c000f3c720f00f0003cf00000000000000000000000000000000010000410000000400010400410030000c30000000000000010010030000c30420c01c00071c30030070001c70000000000000000000008000218000000200018600008018000618200600600038e00010030000c30200600600038618038038000e38e00e00e00079e0000000000020c00000060001c70000801c00071c20070070003cf0c41c03c000f3c600e00e00038e1c01c03c000f3c720f00f0007df3c03c07c001f7c000000000018600008018000638000600600038e18018038000e38600e00e00039e30030030001c30600e00e00038e38078078001e79e01e01e00079e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B3
