import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B6.result
def raw := trimStage Profile17B7.data 14 8 5 source
def mask : Nat := 0x20800000000000c30000000000030c00000020000c30000021c30c71c00821c71c73cf0000000000000000000000000020000000000021800000020001870000021c21871c00000020001860000021801871c20861c71c73cf0861873c61cf3c00000000000000000000000020c00000000000830000000800871c00001c31c31c70000021c01c71c00801831831c70870c71c71c73c21c71c73c73cf00000000000208000000200018600000008208618000008600618600218618618e38000000400410400218618418e38618638e38e38e18638e38c39e7800000000000c70000021c21871c00001831c31c70020871c61cf3c21c31c73c73cf0861c73c61cf3c21c71c71c73cf1c71cf3cf3cf3c73c73cf3cf3df00000000000410000000400010400000410410c30000010400430c00410c30c30c30000000000020800410430030c30430c30c30c71c10c30c70831c70000000000018600000218018638000018618618600218618418e38218638638638e00010430010c30018638e10638e18e18e38e38e78638e38e30e79e0000021861871c00821871873cf0060871c71cf3c61871cf18f3cf1871cf3cf3cf3c618638e10e79e18f1cf3ce3cf3cf3cf3cf7cf7df3cf3df7de7df7c000018618638e00418638638e38018638e38e38e18638e38c39e78638e38e78e79e10c30c70031c70638e38e30e79e38e39e79e79e78e78e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 3 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 3
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h3 : x < 6
  · exact MaskColumns.fits_at fits3 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
