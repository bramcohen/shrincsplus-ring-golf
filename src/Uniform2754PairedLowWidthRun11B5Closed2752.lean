import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B6.result
def raw := trimStage Profile17B7.data 11 8 5 source
def mask : Nat := 0x820000000000020800000000000820000020820871c00000870c31c70000000000000000000000000000000000000000800000000000820000000820871c00000000000860000000800871c00821871c71cf0021871c61cf3c00000000000000000000000000800000000000020000000800031c00000820820c70000000800871c00000820821c70020071c71c71c01821c71c73cf00000000000000000000000008600000000000618000000200218600000618618e38000000400010400008618018e38218618e18e38e18618e38c38e3800000000000820000000800871c00000820821c70000821c21c73c00821c71c71cf0020861c21cf3c01821c71c71cf0871cf3cf1cf3c61c73cf3cf3cf00000000000010000000000010400000010010410000000400430c00010430430c30000000000020800010430030c30410c30c30c71c10c30c30831c70000000000008600000008008618000008218218600008618018e38018218638638e00000410010c30018218610638e18618e38e38e38638638e30e39e0000000820871c00000871871cf0020061c71c71c00861cf18f3cf0871cf3cf3cf3c218618e10e38e0871cf3ce3cf3c73c73cf3cf7df1cf3df3de3df7c000000218618e00000618618e38000018638638e00618e38438e78638638e38e39e00430c30031c70638638e30e79e38e39e79e79e78e38e79e71e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 2
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h2 : x < 5
  · exact MaskColumns.fits_at fits2 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits5 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
