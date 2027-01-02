import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 19)
def raw := trimStage Profile28B9.data 19 8 10 source
def mask : Nat := 0x20000000000000000000000000000000000800030c00000820021c70000000000000000000000000000000000000000000000000000000000000800021c00000000000000000000800020800000860821c70000821c21871c00000000000000000000000000000000000000000000000000020800000000800c30000000800030800000020000c30020030c70c71c00821c71c31c700000000000000000000000000000000000000208000000000008200000218208618000000000000000000018008618008218618638e00218618418e3800000000000020000000000021c00000000800c30000000800871c00801c71c31c70000821c00871c00801870821c70870c71c71cf3c21c71c71c73cf00000000000000000000000000000000000000410000000000010400000010410c30000000000000000000010000410010410c10430c00410430010c30000000000000000000000000218000000000008600000008008618000018618218600000010000410000008600218608608618618e38018618610638e0000000000020800000020021c70000020860871c00020870873cf0860871c71cf3c008618600638e0060871c61cf1c61c73cf3c73cf1871cf3ce3cf3c000000000018600000018018638000018618618600018618018e38018638638638e00010430010c30018618610638e18e18e38e38e38638638e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
