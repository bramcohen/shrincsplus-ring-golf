import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B5.result
def raw := trimStage Profile17B7.data 16 8 4 source
def mask : Nat := 0x20800000000000830000000800071c00000030821cf0000000800071c00000030001c70000823c71cf3c00861cf1c73cf0000000000020800000000001860000000800071c00000060001c70000821c618f3c00000060001860000821c018f3c20871cf1c77df1861c73c63df7c00000000000830000000800071c00000020801c70000001c00873c00021871c71cf0000821c01cf3c00020871831cf0861c71c71cf3c21c71cf3c73cf00000000000618000000600018600000018218e38000200600638e00218638618e38000000400430c00018638418e38618e38e38e79e18638e78c39e7800000020001c70000821c218f3c00000871c71cf0021c63c61cf3c21871cf3c73cf0821c63c61cf3c21871cf1c73cf1c71cf3cf3df7c73cf3cf3cf7df00000000000410000000400030c00000010410c30000400c00430c10410430c31c70000000800020810410430031c70c10c31c30c71c30c30c70831c70000000200018600008018018e38000018618638e00018638018e38218618e38638e00010430010c30018618e10638e18e38e38e39e78638e39e30e79e0000021c618f3c000618f1873cf0021871c71cf3c61871cf18f7df1871cf3cf3df7c618e38e10e79e1873cf3ce3df7cf3cf3df7cf7df3cf3df7de7df7c000000618638e00018638639e78018638e38e39e18638e78c39e78638e39e78e79e10430c70031c70638e39e30e79e38e39e79e7bef8e39e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 2 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 3
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h3 : x < 5
  · exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
