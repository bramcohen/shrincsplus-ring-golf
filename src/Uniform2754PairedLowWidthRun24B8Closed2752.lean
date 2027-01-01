import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B9.result
def raw := trimStage Profile28B9.data 24 8 8 source
def mask : Nat := 0x820000000000020800000820821c70000000800030800000020001c30020871c71cf3c20821c71c73cf0000000000000000000000000820000000800061800000020001860000821c61871c00000020001860000821800871c61861c71c73cf1861c73c61cf3c00000000000820000000800031c00000020800c70000021c00871c00821c71c31c70000821c00871c00821870831c71871c71c71cf3c61c71c71c73cf00000000000218000000200018600000218208618000000600218608618638618e38000000400010400218618018e38618638e38e38e18638e38439e3800000020821c70000821c21871c00821c71c71c70821861c21cf3c61c71c71c73cf0861c63c21cf3c21c71c71c73cf1cf1cf3cf3cf3c73c73cf3cf3cf00000000000410000000400010400000010410c30000000400430c10410430430c30000000000020000410430010c30430c30c30c71c10c30c30831c70000000200018600000018018618000018618618600018618018e38618638e38638e00010430010c30018618610638e18e18e38e38e38638638e30e38e0000821c61871c00861871873cf0861871c71cf3c61871cf18f3cf1cf1cf3cf3cf3c618638e10e38e1871cf3ce3cf3cf3cf3cf3cf7df3cf3cf7ce3df7c000018618638e00418638638e38018638e38638e18638e38439e78638e38e38e79e10430c30031c70638e38e30e78e38e39e79e79e78e38e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
