import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B10.result
def raw := trimStage Profile28B9.data 25 8 9 source
def mask : Nat := 0x20800000020000c30000000000020800000000000c20000021c20871c00820870833c70000000000000000000000000020000000000020800000000000820000021820871c00000000000820000001800871820861871873cf0861861c61cf3c00000000000000000000000020c00000000000c30000000800871c00800c71c31c70000001c00871c00000830821c70870c71c71c71c21c71c71c73cf00000000000208000000000018600000008008618000000600218600218618618e38000000000010400008618018e18618618e18e38e18618638438e3800000020001c70000021c00871c00000871821c70020861c21cf3c21c71c71c73cf0021861c01cf3c21871c71873c71c71cf3cf3cf3c71c73cf3cf3cf00000000000010000000000010400000010010410000000400410400410430410c30000000000000000010430010c30410c30c30c70c10430c30031c30000000000008600000018008618000008618218600008218018e38218618618638e00000010010c30018218610638618618e38e38e38618638e30e38e0000021820871c00821870873cf0060871c71cf3c218718f1873cf1871cf3cf3cf3c618618e00e38e1871cf3c61cf3cf3cf3cf3cf7df3cf3cf3ce3df7c000000610618e00018638418e38018618638638e10618638438e38638e38e38e79e10430c30031c30638638e30e38e38e39e79e39e78e38e79e70e79e
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(25+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 25 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 3 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 3 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits4 : MaskColumns.fitsSlice mask raw 4 3 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 3 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
  by_cases h0 : x < 1
  · exact MaskColumns.fits_at fits0 _ (by omega) (by omega)
  by_cases h1 : x < 4
  · exact MaskColumns.fits_at fits1 _ (by omega) (by omega)
  by_cases h4 : x < 7
  · exact MaskColumns.fits_at fits4 _ (by omega) (by omega)
  exact MaskColumns.fits_at fits7 _ (by omega) (by omega)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
