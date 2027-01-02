import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B7.result
def raw := trimStage Profile17B7.data 8 8 6 source
def mask : Nat := 0x20c00000020800c70000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000820821c70000061c21871c00000000000000000000000000000000000000000000000000000800000000000030000000000030c00000000000c30000020830871c00801c31c31c700000000000000000000000000000000000000008000000000008200000008208618000000000010400000218008618008218618638e00618638418e3800000000000000000000000020800000000000030000000800871c00000821c31c70000021c01871c00001831831c70060871c71c73c21c33c73c73cf00000000000000000000000000000000000000410000000000010400000410410c30000000000000000000410010c30010410c30c30c00410c30830c70000000000000000000000000218000000000008200000008008618000018218618600000010010c30000018610618600608e18e18e38018638e30e38e0000000000000800000020021c70000020060871c00000870871cf0020071c71c73c008218600638e0060871c61cf3c21c73cf3cf3cf18f1cf3ce3cf7c000000000008600000018018638000018218618600008618418e38018238638e38e00010430030c30018638e30e38e18e18e39e39e78638e78e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
