import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 21)
def raw := trimStage Profile28B9.data 21 8 10 source
def mask : Nat := 0x820000000000000000000000000800000000800071c00000820821c70000000000000000000000000000000000000000800000000000020000000800871c00000000000000000000800060800020870821c70000821c21871c00000000000000000000000000800000000000020000000000020c00000820800c30000000800070c00000020000c30020870c70c71c00821c71c31c700000000000000000000000000200000000000218000000000018600000218218618000000000000000000018008618008618618638e00218618418e3800000000000820000000800071c00000020800c70000021c00871c00821c71c31c70000821c01871c00821870831c70871c71c71cf3c21c71c71c73cf00000000000000000000000000000000000000410000000000010400000410410c30000000000000000000010010c10010410c10430c00410430010c30000000000000200000000000618000000208008600000018008618008218618618600000010000410000018600218608618618618e38018618610638e0000000800021c00000860021c70000020c60871c00821870873cf0861c71c71cf3c008618600638e0861871c61cf3c61c73cf3cf3cf18f1cf3ce3cf3c000000000018600000018018638000018618618600018638018e38018638e38638e00010430010c30018618e10638e18e18e38e38e38638e38e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 3
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B10
