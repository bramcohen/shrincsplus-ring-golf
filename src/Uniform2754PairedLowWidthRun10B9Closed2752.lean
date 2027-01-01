import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B10.result
def raw := trimStage Profile17B9.data 10 8 9 source
def mask : Nat := 0x800000000000830000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000020800000020021c70000020800871c00000000000000000000000000000000000000000000000000000000000000000020000000000020800000000000020000020020030c00000820821c700000000000000000000000000000000000000008000000000000200000000000618000000000000000000008000618000008618618600008618418e3800000000000000000000000000800000000000020000000000031c00000820820c70000000800871c00000820821c70020071c71c71c01821c71c71cf00000000000000000000000000000000000000010000000000010400000010010410000000000000000000010000410000010410430c00010430010c30000000000000000000000000008000000000000200000008000618000008218218600000000000410000008200018600200618618638018018610638e0000000000000800000000001870000000020031c00000860061c70020061c71c71c000208600638e0020061c61c71c21873c73c73cf0861cf3ce3cf3c000000000000600000000000618000000018018600000018018e38000018638638e00010430010c30018218610638e00618e38e38e38438638e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
