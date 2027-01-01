import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B10.result
def raw := trimStage Profile17B9.data 13 8 9 source
def mask : Nat := 0x20c00000020001c30000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000820821c70000021821871c00000000000000000000000000000000000000000000000000020800000000000830000000000020800000000000820000020c20871c00801831c31c700000000000000000000000000000000000000208000000000008200000008208618000000000000000000008008618000218618638e00218618418e3800000000000000000000000020800000000000830000000800871c00000831c21c70000021800871c00000830821c70060871c71c73c21831c71c73cf00000000000000000000000000000000000000410000000000010400000010410430000000000000000000010010c10010410c10c30c00410430030c30000000000000000000000000218000000000008200000008008618000018218218600000010000410000008600218600608618618e38018218630638e0000000000020800000020021c70000020820871c00020870861cf0020871c71c73c000218600638e0060861c61cf3c61c73cf3cf3cf1871cf3ce3cf3c000000000018600000018018638000010218218600008618018e38018638638638e00010430030c30018638e10638e18e18e38e38e78638e38e30e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B9
