import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B8.result
def raw := trimStage Profile17B7.data 13 8 7 source
def mask : Nat := 0x20000000000000000000000000800000000820871c00000820821c70000000000000000000000000000000000000000800000000000820000000800871c00000000000820000000800071800020871871c70020861c61cf3c00000000000000000000000000800000000000000000000000031c00000800800c70000000800871c00000820801c70020071c70c71c00821c71c71c700000000000000000000000008200000000000618000000200018600000218618638000000000010400000218018618018618e18638e08618638438e3800000000000020000000800071c00000000800c70000021c21871c00801c71c71c70000861c01cf3c00821c71871c70871c71cf1cf3c61c73cf3cf3cf00000000000000000000000010400000000000410000000400010400000410410c30000000000000000010410010c30410430c30c31c10410c30831c70000000000000200000008000618000000008018600000218018638008018618638e00000010010c30008018610638e08618e38e38e38618638e30e38e0000000000061c00000860861c70000061c61c71c00861871873cf0861c71cf1cf3c018618e10e38e0861cf3ce1cf3c63c73cf3cf3df18f3cf3ce3df7c000000000018600000018418e38000018618638e00418638438e38018638e38e38e00410c30031c70418638e30e38e18e39e39e39e78e38e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 6
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits6 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
