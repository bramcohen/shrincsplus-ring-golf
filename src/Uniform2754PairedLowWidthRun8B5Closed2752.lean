import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B6.result
def raw := trimStage Profile17B7.data 8 8 5 source
def mask : Nat := 0x30c00000820821c70000000000000000000000000000000000000000000000000000000000000000020c00000000000820000000000031800000860821c70000861c61c73c00000000000000000000000000000000000000000000000000020c00000000800830000000800871c00000000800c30000030c70c71c00801c71c71c700000000000000000000000000200000000000208000000000018600000208218618000000000010400000218018618008218618638e00618638438e3800000000000000000000000020c00000000800830000000800871c00001831c31c70000021c01c71c00801c71871c70070871c71cf3c21c73c73c73cf00000000000000000000000000400000000000410000000400010400000410410c30000000000000000000410010c30010430c30c30c00410c30831c70000000000000200000000000218000000008008600000018018618000018618618600000010010c30008018610618e00608e18e18e38018638e30e38e0000000000020c00000020821c70000020860871c00021871873cf0060871cf1cf3c008618e10e38e0060871ce1cf3c61c73cf3cf3cf18f1cf3ce3df7c000000000018600000018418e38000018618618e00018638438e38018638e38e38e00410c30031c70018638e30e38e18e18e39e39e78638e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 7 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
