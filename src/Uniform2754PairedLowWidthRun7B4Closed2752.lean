import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B5.result
def raw := trimStage Profile17B7.data 7 8 4 source
def mask : Nat := 0x30c00000020001c70000000000000000000000000000000000000000000000000000000000000000020c00000000000820000000000031c00000020821c70000021c21873c00000000000000000000000000000000000000000000000000020c00000000000830000000000071c00000000000c30000020c30871c00000871c31c700000000000000000000000000200000000000008000000000008600000008208618000000000010400000018008618000218618638e00218638418e3800000000000000000000000020c00000000000030000000800871c00000821c21c70000001c01873c00000871821c70020871c71cf3c01871c73c73cf00000000000000000000000000400000000000410000000000010400000010410c30000000000000800000010010c30000410c30c31c00410430831c70000000000000000000000000218000000000008600000018008618000008218218e00000010010c30000008610618e00208618e18e38018638e30e38e0000000000000c00000020021c70000000020071c00000070863cf0000061c71cf3c000618e00638e0020861c61cf3c01873cf3cf3cf0871cf3ce3df7c000000000008600000018008638000000218218e00008038418e38000218638638e00010430031c70018618e30e39e00618e38e39e78638e39e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
