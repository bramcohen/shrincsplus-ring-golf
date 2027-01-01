import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B9.result
def raw := trimStage Profile17B9.data 10 8 8 source
def mask : Nat := 0x20800000000000c30000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000020821c70000021821871c00000000000000000000000000000000000000000000000000000800000000000030000000000020800000000000820000020820871c00001831c31c700000000000000000000000000000000000000008000000000008200000008208618000000000000000000008008618000218618638e00208618418e3800000000000000000000000020800000000000020000000800871c00000821821c70000021800871c00000820821c70020871c71c73c01821c71c73cf00000000000000000000000000000000000000010000000000010400000010410430000000000000000000010010c10000410c10c30c00410430030c30000000000000000000000000218000000000008200000008008618000008218218600000010000410000018200218600608618618e38018238630638e0000000000000800000020021c70000000020871c00000870861cf0020871c71c73c000218600638e0020861c61cf3c21c73cf3cf3cf1871cf3ce3cf3c000000000008600000018018638000000218218600000618418e38018218638638e00010430030c30018638e30638e18e18e38e38e78638e38e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B8
