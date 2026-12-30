import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9Closed2752
import Uniform2754PairedLowDigitTest
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B10.result
def raw := trimStage ClosedProfile28B9.data 28 9 9 source
def mask : Nat := 0x820000000000020800000020821c70000000000020800000020001c20020831c30cf1c00821c70873c70000000000000000000000000820000000800061800000020001860000821c21871c00000000001820000021800871861861c71873cf1861873c61cf3c00000000000820000000800031c00000020800c30000001c00871c00821c71c31c70000821c00871c00800870821c71871c71c71cf3c61c71c71c73cf00000000000208000000200018600000218208618000000600218608218618618e38000000400010400218618018e18618618e18e38e18618e38438e3800000020021c70000821c00871c00821871c31c70821861c21cf3c61c71c71c73cf0821861c01cf3c21c71c71c73cf1c71cf3cf3cf3c73c73cf3cf3cf00000000000410000000400010400000010010c30000000400430410410430430c30000000000000000010430010c30410c30c30c71c10430c30031c30000000200018600000018008618000018618218600018618018e38618618e18638e00000010010c30018618610638618e18e38e38e38618638e30e38e0000821c21871c00861871873cf0861871c71cf3c61871cf18f3cf1c71cf3cf3cf3c618618e00e38e1871cf3c61cf3cf3cf3cf3cf7df3cf3cf3ce3df7c000010618638e00018638618e38018618e38638e18618638438e38638e38e38e79e10430c30031c30638e38e30e38e38e39e79e39e78e38e79e70e79e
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
