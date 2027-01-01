import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B8.result
def raw := trimStage Profile28B7.data 21 8 7 source
def mask : Nat := 0x20000000000020800000820821c70000000800070800000020001c30020871c71cf3c20821c71c73cf0000000000000000000000000820000000800061c00000020001860000821c61871c00000020001860000821c01871c61871cf1c73cf1861c73c61cf3c00000000000820000000800031c00000020800c70000021c00871c00821c71c71c70000821c01871c00821c70831c70871c71c71cf3c61c71c71c73cf00000000000218000000200018600000218218618000008600618608618638618e38000000400010400218638018e38618638e38e38e18638e38c39e3800000020821c70000821c21c71c00821c71c71c70821c71c61cf3c61c71c73c73cf0861c73c21cf3c21c71c71c73cf1cf1cf3cf3cf3c73cf3cf3cf7cf00000000000410000000400010400000410410c30000010400430c10410c30c30c30000000000020800410430030c30c30c30c30c71c10c30c70831c70000000200018600000018018638000018618618600218618018e38618638e38638e00010430010c30218618e10638e18e18e38e39e78638e38e30e79e0000021c61873c00861871873cf0861871c71cf3c61871cf18f3cf1cf1cf3cf3cf3c618e38e10e78e18f1cf3ce3cf3cf3cf3df7cf7df3cf3df7de3df7c000018618638e00418638638e38018638e38e38e18638e38439e78638e38e38e79e10430c30031c70638e38e30e79e38e39e79e79e78e78e79e71e79e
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
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 2 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 3
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h3 : x < 5
  · exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B7
