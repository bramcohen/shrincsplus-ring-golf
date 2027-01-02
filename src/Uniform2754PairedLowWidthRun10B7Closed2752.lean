import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B8.result
def raw := trimStage Profile17B7.data 10 8 7 source
def mask : Nat := 0x20c00000020821c70000000000000000000000000000000000000000000000000000000000000000020c00000000000000000000000020800000820821c70000061c21871c00000000000000000000000000000000000000000000000000020800000000000830000000000031c00000000000c30000020c70c71c00801c71c31c700000000000000000000000000000000000000208000000000008600000008208618000000000010400000018008618008218618638e00618638418e3800000000000000000000000020c00000000000830000000800871c00000831c31c70000021c01871c00001871831c70060871c71cf3c21c73c73c73cf00000000000000000000000000400000000000410000000000010400000410410c30000000000000000000410010c30010410c30c30c00410c30030c70000000000000000000000000218000000000008600000018008618000018618618600000010010c30000018610618600608618e18e38018638e30638e0000000000020800000020021c70000020860871c00021870873cf0020871c71cf3c008618600638e0060871c61cf3c61c73cf3cf3cf18f1cf3ce3cf7c000000000018600000018018638000018618618e00018638418e38018638e38e38e00010430030c30018638e30e38e18e18e38e39e78638e78e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
