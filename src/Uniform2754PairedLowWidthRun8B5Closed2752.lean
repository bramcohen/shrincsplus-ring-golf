import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B6.result
def raw := trimStage Profile17B7.data 8 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "mVu{HR{(fN3R6$k;qJ93u!si(nV<9}K<EsQL3=9`a8zkoCFTWtIP{;g7z#xPqQu>4_`j1->f9K=1U>g?nbP3upPftMzTu-E3ip+uqoIV5Krp9-?{DY*f)JlBt3|UbZJE1bpb_@?9Wtna=?o2~SXXEnq~_q+4j2)MEt5s~&@ZrVZPlm_%wOnMPB*hVWK6nWH?kwcLDSj!YSHl<0&!nd)|I7W&nB%{@7")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits2)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
