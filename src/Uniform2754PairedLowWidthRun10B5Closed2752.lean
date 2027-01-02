import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B6.result
def raw := trimStage Profile17B7.data 10 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "1X*}?$Tp~*Nh^I~o+pSD=1in^=z__4zY*}>ml2DOeqjz_fI&LHIB%%AUF7Q8Ri7BQJ*qus!jrp(uuUHE0|$+>{`:9Qw*_OH{<xGwJxyEkuluuEXvOARAY{?db%IqE$m5:%aEi~qOkrYUdE@;(zu22AN`17V=vv$g%^l!~^}c$X>yICa1NEV4Thfo9@%A{<A%}0Gy5nw(tsf2;KEnUeg:o?g@YPCgh<w?|&!")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits6))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
