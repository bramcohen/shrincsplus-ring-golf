import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B10.result
def raw := trimStage Profile28B9.data 21 8 9 source
def mask : Nat := 0x830000000000020000000000000820000020c20871c00000870821c70000000000000000000000000000000000000020800000000000820000000820871c00000000000820000000800071800821871871c70021861c21cf3c00000000000000000000000020800000000000820000000800071c00000830821c70000000800871c00000820821c70020871c71c71c21821c71c71c700000000000000000000000008200000008000618000000200018600008618618e38000000000010400008218018618218618e18638e18618638438e3800000000000820000000800871c00000820821c70000821c21c71c21821c71c71cf0020861c01cf3c00821c71871c71871cf3cf1cf3c61c73cf3c73cf00000000000000000000000010400000010000410000000400010400010430410c30000000000000000010410010c30410430c30c30c10410c30031c30000000000008200000008000618000008208218600000218018618018218618638e00000010010c10008218610638618618e38e18e38618638e30e38e0000000820871c00020870861cf0020861c71c71c008618f1873cf1871cf3cf1cf3c218618e00638e1861c73c61cf3c73c73cf3cf3cf18f3cf3ce3df7c000000600018600000418418e38010218618638e00618638438e38618638e38e38e00410430030c30418638e30e38e38e38e38e39e78e38e79e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 6
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
