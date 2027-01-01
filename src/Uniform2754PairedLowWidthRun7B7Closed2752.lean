import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B8.result
def raw := trimStage Profile17B7.data 7 8 7 source
def mask : Nat := 0x830000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000020800000020021c70000020820871c00000000000000000000000000000000000000000000000000000000000000000000000000000020800000000000020000000020030c00000821c21c700000000000000000000000000000000000000000000000000000200000000000218000000000000000000008008618000008618618600008618418e3800000000000000000000000000800000000000000000000000031c00000800800c70000000800871c00000820821c70020071c71c71c01821c71c73cf00000000000000000000000000000000000000010000000000010400000010410410000000000000000000010010410000410410430c00410430030c30000000000000000000000000008000000000000200000000000618000008218218600000000000410000008200218600200618618e38018218630638e0000000000000800000000000870000000020021c00000860061c70000061c71c71c000218600638e0020061c61c73c01823c73c73cf0871cf3ce3cf3c000000000000200000000000618000000018018600000018018e38000018638638e00000430030c30018218630638e00618e38e38e78438638e70e79e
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
