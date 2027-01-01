import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B9.result
def raw := trimStage Profile28B9.data 22 8 8 source
def mask : Nat := 0x20800000020001c70000000000020800000020001c20000021c20cf1c00821c71873cf0000000000000000000000000820000000000021800000020001860000021c21871c00000000001820000021800871820861c71c73cf0861873c61cf3c00000000000020000000000020c00000000000c30000000800871c00801c71c31c70000021c00871c00000870821c70870c71c71cf3c21c71c71c73cf00000000000208000000200018600000018208618000000600218600218618618e38000000400010400218618018e38618638e38e38e18618e38438e3800000020001c70000021c00871c00801871c31c70020861c21cf3c21c71c71c73cf0821861c21cf3c21871c71c73cf1c71cf3cf3cf3c73c73cf3cf3cf00000000000410000000400010400000010410c30000000400430c00410430430c30000000000020000010430010c30410c30c30c71c10430c30831c70000000000018600000018008618000018618218600008618018e38218618638638e00000410010c30018618610638e18e18e38e38e38638638e30e38e0000021820871c00861871873cf0860871c71cf3c61871cf18f3cf1871cf3cf3cf3c618618e10e38e1871cf3ce3cf3cf3cf3cf3cf7df3cf3cf3ce3df7c000000618638e00018638618e38018618e38638e10618e38439e78638e38e38e79e10430c30031c70638e38e30e78e38e39e79e79e78e38e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(22+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 22 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B8
