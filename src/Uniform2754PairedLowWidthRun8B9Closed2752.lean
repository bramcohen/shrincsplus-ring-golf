import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B10.result
def raw := trimStage Profile17B9.data 8 8 9 source
def mask : Nat := 0x820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000870000000800871c00000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000020030c00000820800c700000000000000000000000000000000000000000000000000000000000000000218000000000000000000000000618000008608618600000618018e3800000000000000000000000000000000000000000000000000020c00000000800c30000000800871c00000000800c70000070c70c71c00801c71c71c700000000000000000000000000000000000000000000000000000000000000000410000000000000000000010000410000010410430c00000410010c30000000000000000000000000008000000000000000000000000618000000008018600000000000410000000200018600200618618618008018610638e0000000000000000000000000870000000000020c00000020021c70000060870c71c000008600618e0000061c60871c01821c73c73cf00618f1ce1cf3c000000000000200000000000618000000000018600000018018e38000018618618e00000410010c30000018610638e00618e38e38e38018638e30e39e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B9
