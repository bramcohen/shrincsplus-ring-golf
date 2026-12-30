import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7Closed2752
import Uniform2754PairedLowDigitTest
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B8.result
def raw := trimStage ClosedProfile28B7.data 28 9 7 source
def mask : Nat := 0x20000000000020800000020001c70000000800871c20820c70c73cf0000000c00871c00000870821c71871c73c71cf3c61c71cf1cf3cf0000000000020800000020001860000021820871c00000060021c71821871c71cf3c00000060021860821861c018f1c71c71cf1cf7df1871cf3c63df7c00000020001c70000001c00871c00000870c31c70020821c21c71c61c71c71c73cf0821861c01cf1c21831c71c73c71c71cf3cf1cf3c71c73cf3cf3cf00000008008618000000600218600208618618e38000618600638e18618e38e38e38000000400430418618638418e38e38e38e38e79e38e38e38c39e7800020870861c70821c61c61cf3c21c71c71c73cf1871c73c61cf3c71c73cf3cf3cf1861c73c63cf3c71c73cf1c73cf3cf3cf3cf3df7cf3cf3cf3cf7df00000010000410000000400430c00010430410c30000410c00430c10430c30c31c70000000000020810410c30030c30c30c31c30c71c30c30c70831c70000008608218600018618218e38018618618638e18618638418e38618638e38e38e00410430010c30618638e10638e38e38e38e39e78e38e38e30e79e0821861c71cf3c61871cf18f3cf1871cf3cf3cf3c61cf3cf18f7df3cf3cf3cf3df7c638e38e10e79e3cf3cf3ce3df3cf3cf7df7df7df3cf3df7de7df7c018618e18638e18638e38639e78638638e38e39e18e38e78c39e78e38e79e78e79e30c30c70031c70e38e39e30e79e39e79e79e79e78e79e79e71ef9e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B7
