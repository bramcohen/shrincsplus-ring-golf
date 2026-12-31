import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B5.result
def raw := trimStage Profile28B7.data 19 8 4 source
def mask : Nat := 0x820000000000071c00000020001c70000000800071c00000870823cf0000001c008f3c00000070823cf0821c73c71cf3c20871cf1cf7cf0000000000061800000020001c70000001820873c00000070023cf0001863c71cf7c000000600238e0001823c218f3c61871cf1cf7df1863c77c63df7c00000020001c70000001c00871c00000830821c70000821c21cf3c00831c71c73cf0001821c21cf3c00831c71c73cf1c71c73cf1cf7c71c73cf3cf7df00000018000618000000600238e00008218618e38000608e00638e18618638e39e78000400c00430c18218638439e38618e39e38e79e38638e78c3be7800000070821cf0001821c61cf3c00821c71c73cf0821c73c61cf3c61c73cf3cf3df1861c73c63df7c61c71cf3cf3cf1cf3cf3cf3df7cf3cf3df3cf7df00000010000c30000000400430c00010430410c30000410c00430c10430c30c31c70000000800020810430430031c70c30c31c31c71c30c30c70871c70000000608238e00018238218e38000218618638e08218638438e78618638e38e79e00010430031c70618638e30e78e18e38e78e39e78638e39e30e79e0001861c61cf3c208718f18f3df0861c73cf1cf3c618f3cf38f7df1cf3cf3cf3df7c618e39e10e79e1cf3cf3ce3df7cf3cf7df7df7df3cf3df7de7fffc000618e18638e10438638639e78018638e38e79e18638e78c39e78e38e39e78e79e30c30c70071c70e38e39e30e79e38e79e79e7bef8e79e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 2 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 2
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 6
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  by_cases h6 : x < 8
  · exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits8 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
