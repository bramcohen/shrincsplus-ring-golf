import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B10.result
def raw := trimStage Profile17B9.data 15 8 9 source
def mask : Nat := 0x30c00000020021c70000000000000000000000000000000000000000000000000000000000000000021c00000000000000000000000020800000860821c70000821c21871c00000000000000000000000000000000000000000000000000020800000000800c30000000800070c00000000000c30000020c70c71c00801c71c31c700000000000000000000000000000000000000208000000000008600000218208618000000000010000000018008618008218618638e00218638418e3800000000000020000000000021c00000000800c30000000800871c00801871c31c70000021c01871c00801871821c70870c71c71cf3c21c71c73c73cf00000000000000000000000000000000000000410000000000010400000410410c30000000000000000000010010c10010410c10c30c00410430030c30000000000000000000000000618000000000008600000018008618000018618618600000010000410000018600218600618618e18e38018638630638e0000000000021800000020021c70000020860871c00021870873cf0060871c71cf3c008618600638e0060871c61cf3c61c73cf3cf3cf18f1cf3ce3cf3c000000000018600000018018e38000018618618e00018638418e38018638e38e38e00010430030c30018638e30638e18e18e38e39e78638e38e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B9
