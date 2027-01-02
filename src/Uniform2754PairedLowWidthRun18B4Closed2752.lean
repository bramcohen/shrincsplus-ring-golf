import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B5.result
def raw := trimStage Profile28B7.data 18 8 4 source
def mask : Nat := 0x20000000000021c00000000001c70000000800071c00000870823cf0000001c00871c00000070023cf0021c73c71cf3c20871cf1cf3cf0000000000021800000020001c70000001820871c00000060021c70001861c61cf3c00000060023860001821c018f3c61871cf1cf7df1861c77c63df7c00000000001c70000001800871c00000030821c70000821c21cf3c00821c71c73cf0001821c01cf3c00821871c73cf0871c73cf1cf3c61c73cf3c77df00000008000618000000600238e00008218618e38000608600638e08618638638e78000400c00430c08218638418e38618e38e38e79e18638e78c39e7800000070821cf0000821c21cf3c00821871c73cf0821c63c61cf3c21c73cf3cf3cf1861c73c63df7c61c71cf3c73cf1cf3cf3cf3df7c73cf3df3cf7df00000010000430000000400430c00010430410c30000410c00430c10430c30c31c70000000800020810430430031c70c30c31c30c71c30c30c70871c70000000608218e00008018218e38000218618638e00018638418e38218638e38e79e00010430031c70218618e10e38e18e38e78e39e78638e39e30e79e0000821c618f3c208718f1873cf0861c73cf1cf3c618f1cf18f7df1cf3cf3cf3df7c618e39e10e79e1c73cf3ce3df7cf3cf7df7df7df3cf3df7de7dffc000618e18638e00418638639e78018638e38e79e18638e78c39e78638e39e78e79e10430c70031c70638e39e30e79e38e79e79e7bef8e79e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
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
  by_cases h1 : x < 2
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 6
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
