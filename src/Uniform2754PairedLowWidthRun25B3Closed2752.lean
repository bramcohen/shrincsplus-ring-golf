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
def mask : Nat := (eval% MaskColumns.widthMask "3hZ4}XH1>)d%;TtY{yl*T%vzrp6a<bO$%;Pho@kId>wjk0(CrBJ`8)sk|#:G(_sO?$lWx|d&YTuAZuCR0H^7Nq6My&2w6F_xe|B3rvJUX27&z:s!Pj>l3mNVvF^4Y9k+8q<EV~+uV*8WNQV1z{``9P`gtl0=9K&<bQ#Y;307&:H|*Sizhdm|mu")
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
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits6 fits8))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
