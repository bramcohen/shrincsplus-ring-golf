import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 18)
def raw := trimStage Profile28B9.data 18 8 10 source
def mask : Nat := 0x30c00000020021c70000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000860821c70000821c01871c00000000000000000000000000000000000000000000000000020800000000800c30000000800030800000000000c30000020c30c71c00801c71c31c700000000000000000000000000000000000000208000000000008200000018208618000000000000000000018008618008218618638e00218618418e3800000000000020000000000020c00000000800c30000000800871c00801831c31c70000021c00871c00800830821c70870c71c71c73c21c71c71c73cf00000000000000000000000000000000000000410000000000010400000010410430000000000000000000010000410000410c10430c00010430010c30000000000000000000000000218000000000008200000008008618000018618218600000010000410000008600218600608618618e38018218610638e0000000000020800000020021c70000020860871c00020870861cf0060871c71c73c008618600638e0060871c61cf1c61c73cf3c73cf1871cf3ce3cf3c000000000008600000018018618000018618218600018618018e38018618638638e00010430010c30018618610638e18e18e38e38e38638638e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B10
