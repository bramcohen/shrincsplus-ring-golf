import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 7)
def raw := trimStage Profile17B9.data 7 8 10 source
def mask : Nat := 0x820000000000031800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000800c30000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000020821860000021800861800000000000000000000000000000000000000000000000000000800000000000830000000000030c00000000000c30000020830831c00001831c31c700000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000410000000410410c00000010010c3000000000000000000000000000000000000000000000000000020800000000800820000000000041000000000000820000020860861800001821021860000000000000000000000000020000000000000800000000021c70000020820831c00000020021860000020820871c00801c71c71c70060871c61cf3c000000000000000000000000218000000000008200000008008618000008218218600000010010c30000018610218600608618e18e38018638630638e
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B10
