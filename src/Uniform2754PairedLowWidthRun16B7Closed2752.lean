import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B8.result
def raw := trimStage Profile17B7.data 16 8 7 source
def mask : Nat := 0x830000000000020800000000000820000020c20871c00000870873c70000000000000000000000000000000000000020800000000000820000020820871c00000000001820000001800871800821871873cf0821871c61cf3c00000000000000000000000020800000000000820000000800871c00000830c21c70000001800871c00000830821c70020871c71c71c21c31c71c73cf00000000000008000000000008600000008008618000000600218600008618618e38000000400010400008618018e38618618e18e38e18618e38438e3800000000000830000000800871c00000820821c70000821c21c73c01821c71c73cf0021861c21cf3c01821c71c73cf1871cf3cf3cf3c61c73cf3cf3cf00000000000010000000000010400000010010430000000400430c00410430430c30000000000020000010430010c30410c30c30c71c10430c30831c70000000000008600000008008618000008218218600008218018e38018218618638e00000410010c30018218610638e18618e38e38e38638638e30e38e0000000820871c00020870873cf0020861c71c73c218618f1873cf1871cf3cf3cf3c218618e10e38e1871cf3ce3cf3c73cf3cf3cf7df3cf3cf3ce3df7c000000610618e00018618618e38018218638638e00618638438e78638638e38e79e10430c30031c70638638e30e78e38e39e79e39e78e38e79e71e79e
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
theorem fits1 : MaskColumns.fitsSlice mask raw 1 3 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 3 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 4
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
