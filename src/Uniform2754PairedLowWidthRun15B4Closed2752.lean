import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B5.result
def raw := trimStage Profile17B7.data 15 8 4 source
def mask : Nat := 0x800000000000820000000000031c00000020001c70000000800071c00000020001c70000821c71cf3c000218f1c73cf0000000000000800000000000860000000800071c00000020001c70000821c618f3c00000060001860000801c018f3c208718f1c73df1861c73c63df7c00000000000820000000800071c00000000000c70000001c00871c00000871c31c70000821c018f3c00020871831c70821c71c71cf3c21c71cf3c73cf00000000000618000000200018600000018208638000000600638e00018638618e38000000400430c00018638018e38618e38e38e79e18638e38c39e7800000020001c70000001c20873c00000871c21cf0001861c61cf3c21871cf3c73cf0821c63c61cf3c21871cf1c73cf1c71cf3cf3df7c71cf3cf3cf7df00000000000410000000400030c00000010410c30000400c00430c00410430c31c70000000800020800010430031c70410c31c30c71c30430c70831c70000000200018600000018018e38000008618638e00018638018e38018618e38638e00010430010c30018618e10638e18638e38e39e78638e38e30e79e0000001c20873c000618f1873cf0020861c71cf3c618718f18f7df1871cf3cf3df7c618e18e10e79e1871cf3ce3df7c73cf3df7cf7df3cf3df7de7df7c000000618638e00018638638e78010618e38639e18638e38c39e78638e39e38e79e10430c70031c70638e39e30e79e38e39e79e79ef8e39e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 3 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 3
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h3 : x < 6
  · exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
