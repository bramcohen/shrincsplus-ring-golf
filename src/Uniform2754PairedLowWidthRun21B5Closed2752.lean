import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B6.result
def raw := trimStage Profile28B7.data 21 8 5 source
def mask : Nat := 0x20000000000020c00000020000c30000000800871c00821c71c73cf0000021c00871c00000870821c71871c73c71cf3c61c73cf1cf3cf0000000000020800000020021c70000021820871c00020870061c71861871c71cf3c00000860061860821861c21cf3c71c73cf3cf7df1871cf3c63df7c00000020821c70000821c20871c00801c31c31c70820871c21cf3c61c71c71c73cf0821c71c21cf3c21c31c71c73c71c71cf3cf3cf3c71c73cf3cf3cf00000018208618000208600618600218618618e38208618600638e18618e38e38e38000410c00430c18618638438e38e38e38e38e79e38e38e78c39e7800821871c71cf0861c71c71cf3c61c71c71c73cf1871c73c73cf3c73c73cf3cf3cf1871cf3c63cf3c71c73cf3cf3cf3cf3cf3cf3df7cf3cf3df7cf7df00000010410430000410400430c10410430430c30410410c00c30c30c30c30c31c70000000800020810430c30031c30c30c31c31c71c30c30c70871c70000218618618e00218638618e38218618638638e18618638438e38638638e38e38e10410c30030c30638638e30e38e38e38e79e39e78e38e79e70e79e0861873c71cf3c61c73cf1cf3cf1c71cf3cf3cf3c73cf3cf38f7df3cf3cf3df3df7ce38e39e30e79e3cf3cf3ce3df7cf7cf7df7df7df3df3df7de7df7c418638e38e38e18638e38e39e78638e38e38e79e38e38e78c79e78e38e79e79e79e30c30c70871c70e38e79e71e79e79e79e79e7bef9e79e79e71efbe
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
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
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 1 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 2 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 2
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h2 : x < 4
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  by_cases h4 : x < 5
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  by_cases h5 : x < 7
  · exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B5
