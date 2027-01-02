import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B5.result
def raw := trimStage Profile17B7.data 13 8 4 source
def mask : Nat := 0x20000000000020800000000001c70000000000071c00000020001c70000021c208f3c00020871c73cf0000000000000000000000000820000000000021c00000020001c70000001c20871c00000020001860000001c00871c00061871c73cf0821c63c61df7c00000000000020000000000021c00000000000c30000000800871c00000831c21c70000001c00871c00000870821c70020c71c71cf3c00871c71c73cf00000000000218000000200018600000008008618000000600218e00008618618e38000000400030c00018238018e38618618e38e39e18638e38c39e7800000000000c70000001c00871c00000831821c70000821c21cf3c00831c71c73cf0001863c21cf3c00871c71c73cf1871cf3cf3cf3c61c73cf3cf7df00000000000410000000400010c00000010410c30000000400430c00010430430c70000000000020800010430030c30410c31c30c71c10430c70831c70000000000018600000018008638000008618218e00018218018e38008618e38638e00010030010c30008618e10638e18618e38e39e78618e38e30e79e0000000820871c00020871873cf0000861c71cf3c208718f18f3cf0861cf3cf3cf7c618618e10e79e1861cf3ce3cf7c73cf3cf3cf7df1cf3cf7de3df7c000000618638e00018438618e38000618e38638e00638638439e78618e38e38e79e10430c70031c70618e38e30e79e38e39e79e79e78e38e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
