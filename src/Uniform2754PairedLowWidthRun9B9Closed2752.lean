import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B10.result
def raw := trimStage Profile17B9.data 9 8 9 source
def mask : Nat := 0x820000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000020000000020000c70000000800871c00000000000000000000000000000000000000000000000000000000000000000000000000000020800000000000000000000020030c00000820821c700000000000000000000000000000000000000000000000000000200000000000218000000000000000000008000618000008608618600008618418e3800000000000000000000000000800000000000000000000000031c00000000800c70000000800871c00000820801c70020071c70c71c00821c71c71cf00000000000000000000000000000000000000000000000000000400000000000410000000000000000000010000410000010410430c00010430010c30000000000000000000000000008000000000000200000000000618000008218218600000000000410000008200018600200618618638008018610638e0000000000000800000000000870000000020021c00000060021c70000060c71c71c000008600638e0020061c61871c01821c73c73cf08618f3ce1cf3c000000000000200000000000618000000008018600000018018e38000018618638e00000410010c30000018610638e00618e38e38e38438638e30e39e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
