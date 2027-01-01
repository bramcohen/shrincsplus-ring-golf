import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B5.result
def raw := trimStage Profile17B7.data 8 8 4 source
def mask : Nat := 0x800000000000020000000000031c00000020821c70000000000000000000000000000000000000000000000000000020000000000021c00000000000820000000800071c00000070821c70000821c21cf3c00000000000000000000000000000000000000000000000000020c00000000000c30000000800071c00000000000c70000020c70871c00001871c71cf00000000000000000000000000200000000000218000000000018600000018208618000000000010400000018018638000618618638e00218638438e3800000000000000000000000021c00000000000830000000800871c00000831c31c70000001c018f3c00000871831c70020c71c71cf3c01871cf3c73cf00000000000000000000000010400000000000410000000400010400000010410c30000000000020800010030010c30010410c30c31c10410c30831c70000000000000200000000000618000000000008600000018008638000018618618e00000010010c30000018610638e00618638e18e38018638e30e39e0000000000021c00000020021c70000000860871c00020871873cf0020871c71cf3c000618e00638e0021861c61cf3c21c73cf3cf3df1871cf3ce3df7c000000000018600000018018e38000000618618e00018638418e38018638e38e39e00010430031c70018638e30e39e18e38e39e39e78638e79e71e79e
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
