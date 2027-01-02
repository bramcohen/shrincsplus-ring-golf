import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B10.result
def raw := trimStage Profile17B9.data 7 8 9 source
def mask : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000830000000800871c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c00000800800c70000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000020821860000021801861800000000000000000000000000000000000000000000000000020c00000000800830000000800071c00000000000c30000020c70c71c00801c71c71c700000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000410000010410430c00000410010c30000000000000000000000000000000000000000000000000000218000000008008600000000000410000000000018600000618618618000018610618e0000000000000000000000000820000000000000c00000020021c70000020860871c00000060061860000060860871c00821c71c71cf00608f1ce1cf3c000000000000000000000000618000000000008600000018018638000018618618e00000010010c30000018610638e00608e18e18e38018638e30e38e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 9 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B9
