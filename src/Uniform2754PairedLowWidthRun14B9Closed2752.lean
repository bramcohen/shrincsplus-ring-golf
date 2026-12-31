import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B10.result
def raw := trimStage Profile17B9.data 14 8 9 source
def mask : Nat := 0x30c00000020001c70000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000860821c70000021c21871c00000000000000000000000000000000000000000000000000020800000000000c30000000000030800000000000c30000020c30871c00801c71c31c700000000000000000000000000000000000000208000000000008200000008208618000000000010000000018008618008218618638e00218618418e3800000000000000000000000020c00000000000830000000800871c00000831c31c70000021c01871c00000830821c70060871c71cf3c21c71c71c73cf00000000000000000000000000000000000000410000000000010400000010410c30000000000000000000010010c10010410c10c30c00410430030c30000000000000000000000000218000000000008600000008008618000018618218600000010000410000018600218600608618618e38018618630638e0000000000020800000020021c70000020860871c00020870863cf0060871c71cf3c008618600638e0060871c61cf3c61c73cf3cf3cf18f1cf3ce3cf3c000000000018600000018018638000018618618600018638418e38018638e38638e00010430030c30018638e10638e18e18e38e39e78638e38e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 4 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 4
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
