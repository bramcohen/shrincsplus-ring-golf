import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B10.result
def raw := trimStage Profile28B9.data 23 8 9 source
def mask : Nat := 0x800000000000c30000000000020800000000000820000020c20871c00020870821c70000000000000000000000000000000000000020800000000000820000021820871c00000000000820000000800871820821871873cf0821861c61cf3c00000000000000000000000020800000000000830000000800871c00000830c21c70000001800871c00000830821c70820c71c71c71c21831c71c73c700000000000008000000000008600000008008618000000200018600208618618e38000000000010400008218018e18618618e18e38e18618638438e3800000000000870000000800871c00000830821c70000821c21c71c21831c71c73cf0021861c01cf3c21821c71873c71c71cf3cf1cf3c61c73cf3cf3cf00000000000000000000000010400000010000410000000400010400010430410c30000000000000000010410010c30410430c30c30c10410c30031c30000000000008600000018008618000008218218600008218018e38018218618638e00000010010c30008218610638618618e38e38e38618638e30e38e0000020820871c00020870863cf0020861c71c73c218618f1873cf1871cf3cf3cf3c218618e00e38e1871cf3c61cf3c73cf3cf3cf7df3cf3cf3ce3df7c000000600618600018618418e38018618618638e00618638438e38638638e38e38e00410430031c30618638e30e38e38e38e79e39e78e38e79e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 5
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
