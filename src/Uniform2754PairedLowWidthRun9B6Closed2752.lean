import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B7.result
def raw := trimStage Profile17B7.data 9 8 6 source
def mask : Nat := 0x30c00000820821c70000000000000000000000000000000000000000000000000000000000000000020c00000000000020000000000020800000860821c70000861c61c71c00000000000000000000000000000000000000000000000000020800000000800830000000800071c00000000000c30000030c70c71c00801c71c71c700000000000000000000000000000000000000208000000000008600000208218618000000000010400000218018618008218618638e00618638438e3800000000000000000000000020c00000000000830000000800871c00001831c31c70000021c01c71c00801871831c70070871c71cf3c21c73c73c73cf00000000000000000000000000400000000000410000000000010400000410410c30000000000000000000410010c30010430c30c30c10410c30831c70000000000000000000000000218000000008008600000018018618000018618618600000010010c30008018610618600618e18e18e38218638e30e38e0000000000020800000020821c70000020860871c00021871873cf0060871cf1cf3c008618e10638e0060871c61cf3c61c73cf3cf3cf18f1cf3ce3df7c000000000018600000018018638000018618618e00018638438e38018638e38e38e00410c30031c70018638e30e38e18e38e39e39e78638e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
