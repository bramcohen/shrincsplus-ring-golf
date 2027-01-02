import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B7.result
def raw := trimStage Profile17B7.data 12 8 6 source
def mask : Nat := 0x820000000000020800000000000820000020820871c00000870821c70000000000000000000000000000000000000000800000000000820000000820871c00000000000820000000800871800821871871c70020871c61cf3c00000000000000000000000000800000000000000000000000031c00000820820c70000000800871c00000820821c70020071c71c71c01821c71c71cf00000000000000000000000008200000000000618000000200018600000618618638000000000010400008618018e18218618e18e38e18618e38438e3800000000000020000000800871c00000800800c70000021c21c71c00821c71c71c70020861c21cf3c00821c71c71c71871cf1cf1cf3c61c73cf3cf3cf00000000000000000000000010400000000000410000000400410c00010430410c30000000000020000010430010c30410430c30c71c10430c30831c70000000000000200000008008618000008218218600000218018e38018218618638e00000410010c30018218610638e18618e38e38e38638638e30e38e0000000020061c00000870861cf0020061c71c71c00861871873cf0871cf1cf1cf3c218618e10e38e0871cf3ce1cf3c73c73cf3cf3df1cf3cf3de3df7c000000000018600000618618e38000018618638e00618638438e38638638e38e39e00430c30031c70638638e30e38e38e39e79e39e78e38e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B6
