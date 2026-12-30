import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7Closed2752
import Uniform2754PairedLowDigitTest
import Uniform2754PairedLowWidthRun17B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B8.result
def raw := stage ClosedProfile17B7.data 17 8 7 source
def mask : Nat := 0x800000000000c30000000000020800000000000c20000021c20871c00821870873cf0000000000000000000000000020000000000020800000000000820000021820871c00000000001820000001800871c00821871c73cf0861873c61cf3c00000000000000000000000020800000000000830000000800871c00000831c31c70000021c00871c00000830821c70860871c71c71c21c31c71c73cf00000000000008000000000018600000008208618000000600218600208618618e38000000400010400008618018e38618618e38e38e18618e38438e3800000000000870000000800871c00000831821c70020861c21cf3c21831c71c73cf0021861c21cf3c21831c71c73cf1c71cf3cf3cf3c73c73cf3cf3cf00000000000010000000000010400000010410430000000400430c00410430430c30000000000020000010430010c30410c30c30c71c10430c30831c70000000000008600000018008618000008218218600008618018e38018618638638e00000410010c30018218610638e18618e38e38e38638638e30e38e0000020820871c00021871873cf0020871c71cf3c21871cf18f3cf1871cf3cf3cf3c618618e10e38e1871cf3ce3cf3c73cf3cf3cf7df3cf3cf3de3df7c000000618618e00018638618e38018218638638e00618e38439e78638638e38e79e10430c30031c70638638e30e79e38e39e79e79e78e38e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B7
