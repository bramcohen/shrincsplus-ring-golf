import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 16)
def raw := trimStage Profile17B9.data 16 8 10 source
def mask : Nat := 0x20c00000020001c30000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000820821c70000021800871c00000000000000000000000000000000000000000000000000020800000000000830000000000020800000000000820000020c20871c00800831c31c700000000000000000000000000000000000000208000000000008200000008208618000000000000000000008008618000218618638e00208618418e3800000000000000000000000020800000000000830000000800871c00000831c21c70000021800871c00000830821c70020871c71c71c21831c71c73cf00000000000000000000000000000000000000010000000000010400000010010410000000000000000000010000410000410410430c00010430010c30000000000000000000000000208000000000008200000008000618000008218218600000000000410000008200218600608618618e38018218610638e0000000000020800000020021c70000020820871c00020870861c70020871c71c71c000218600638e0020861c61c71c21c73c73c73cf1871cf3ce3cf3c000000000008600000018008618000000218218600000618018e38018218638638e00010430010c30018218610638e18618e38e38e38638638e30e38e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
