import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B4.result
def raw := trimStage Profile28B7.data 25 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/+1O1#+#1++O+P+V'R'P'O'P'33O3#3#3.V.O.#.#.++O+#+#+..O.#.#.]&O&&O&P&V++O+#+#1U+'R'O)/O/#)#/++O+#+#+''O'#'#'`$R$#$/4O4#4#4S/O)/O/P/22O2#2#2//O/#/#/))O)#)#))/O/P/))O)P)V..O3#.#3Q.Q&&O&#&#.&.O.Q8Q.O&&O&#&#&`%%O%#%#%+1O1#1#1S+O''O'#'#+*)O)#)#)++O+#+#1''O'#'#'V$P$#$P$S$..O.#.#.V&&O&#&#&_.%R%#&%%O%Y%S0Om3n%l.$'O'#$#'&.O.#.g$%O%j&O&Q$j$#$V&l.&&O&#&o&%%O%#%O8O&#&O%l%U&(0O(#(g((Q8("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(25+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 25 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 2 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits4) fits6) fits8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
